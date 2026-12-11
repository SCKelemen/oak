package asm

// Semantic verification of straight-line bodies (docs/spec/94-assembler.md
// §8, first increment). The Oak fallback body is the specification. A
// straight-line asm body is executed symbolically over a term language
// transliterating Oak.AssemblerSemantics (registers as 64-bit values, wN
// writes zero-extend, wN reads truncate); the Oak expression lowers to the
// same language under Oak's total wrapping arithmetic; then:
//
//   - equal canonical LINEAR normal forms (sums of parameters and constants
//     modulo 2^width; lsl by a constant is multiplication) are a PROOF for
//     that subset;
//   - otherwise both terms are evaluated on a deterministic witness set;
//     disagreement is a definite mismatch (a hard error), agreement is
//     EVIDENCE and is labeled so;
//   - anything the executor or the lowering cannot express (labels, calls,
//     memory, system instructions, non-constant shift counts, unsupported
//     operators) is TRUSTED per §5 and labeled so.
//
// The verifier only tightens: it never admits a body the seam checker
// rejected, and its verdicts are labeled proof / evidence / trusted.

import (
	"fmt"
	"github.com/SCKelemen/oak/typechecker"
	"math"
	"math/bits"
	"os"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"time"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/semir"
)

// --- terms ---------------------------------------------------------------

type termKind uint8

const (
	termParam termKind = iota
	termConst
	termBinary
	termCmp    // a condition code over two operands; the value is 1 or 0
	termIte    // cond ? left : right
	termSelect // name[left]: a span element at a symbolic 32-bit index
	// termFloat is a floating-point operation (op over the IEEE bit
	// patterns left, right, cond — up to three operands, the third in
	// cond) at the result width: evaluated as the IEEE operation on a
	// witness, decided as an uninterpreted function (asm/floats_ops.go,
	// Oak.Uninterpreted).
	termFloat
	// termApply is an n-ary uninterpreted application. The name, result
	// width, arity, argument widths, and argument values identify the
	// application; the bit-level decider assumes only congruence. It is the
	// general application primitive used by compact semantic summaries.
	termApply
	// termQuant is a bounded quantifier over a fresh parameter (name, its
	// width in value): op "forall" or "exists", left the 1-bit body
	// (docs/spec/10-syntax.md section 3e). A witness enumerates the
	// domain; the blaster eliminates the parameter's variables from the
	// body's diagram bit by bit (asm/blast.go).
	termQuant
)

// quantTerm is the quantifier op over the bound parameter name of the
// given width, body a 1-bit term; right is the parameter's own term, so a
// serialization numbers it before the terms that read it (the Oak
// solver's evaluator restarts the body there for every value).
func quantTerm(op, name string, width int, body, param *term) *term {
	return &term{kind: termQuant, width: 1, op: op, name: name, value: uint64(width), left: truncate(body, 1), right: param}
}

// quantifierBound reports a name the theorem lowering minted for a
// quantifier's binder (`x@q1`): a leaf of the blast, never a parameter a
// counterexample names.
func quantifierBound(name string) bool { return strings.Contains(name, "@q") }

// selectTerm is the element of span at index: a constant index is the
// element parameter v[k]; a symbolic one is a select node, evaluated
// through the fixed element-content function and blasted as an
// uninterpreted value shared by selects with the same index.
func selectTerm(span string, index *term, width int) *term {
	if index.kind == termConst {
		k := int64(index.value & mask(32))
		if dot := strings.IndexByte(span, '.'); dot > 0 {
			// A record span's leaf memory (`v.a`): its constant element is
			// the parameter `v[k].a`, the name recordFieldTerm gives it, so
			// a read through a derived alias of the leaf and a read through
			// the record span meet in one unknown.
			return paramTerm(spanElemName(span[:dot], k)+span[dot:], width)
		}
		return paramTerm(spanElemName(span, k), width)
	}
	return &term{kind: termSelect, width: width, name: span, left: canonicalIndex(index)}
}

// canonicalIndex spells a memory read's index one way on both sides, so
// the same read is one term (the linear normal form's atom): a mask of
// low ones covering every bit its operand can have set is dropped — the
// machine's read of a u32 argument register under `and 0xFFFFFFFF` is
// the parameter, whose wide reading is zero-extended by convention — and
// the index is taken at 32 bits.
func canonicalIndex(index *term) *term {
	for index.kind == termBinary && index.op == "and" {
		var maskTerm, operand *term
		switch {
		case index.right.kind == termConst:
			maskTerm, operand = index.right, index.left
		case index.left.kind == termConst:
			maskTerm, operand = index.left, index.right
		default:
			return truncate(index, 32)
		}
		k := lowOnes(maskTerm.value & mask(index.width))
		if k < 0 || operand.knownBits() > k {
			break
		}
		index = operand
	}
	return truncate(index, 32)
}

// elementValue is the witness evaluator's fixed memory: element k of span
// name, a deterministic mix so that v[k] and v[i] agree whenever i = k.
func elementValue(span string, k uint64, width int) uint64 {
	h := uint64(1469598103934665603)
	for i := 0; i < len(span); i++ {
		h = (h ^ uint64(span[i])) * 1099511628211
	}
	h ^= (k + 1) * 0x9E3779B97F4A7C15
	h ^= h >> 29
	h *= 0xBF58476D1CE4E5B9
	h ^= h >> 32
	if width > 8 {
		// A wider element is, in the bodies the witnesses run, an index
		// or a count into another span (a literal's start, a table
		// offset): kept below the witness lengths (loopWitnessInputs), so
		// the reads it drives fall inside them rather than trap on every
		// input. Bytes keep the whole mix — the high bit matters to them.
		return h % 23
	}
	return h & mask(width)
}

// witnessMemoryKey is the name under which a witness input says which
// memory its spans hold (witnessElement). No parameter is spelled so.
const witnessMemoryKey = "\x00memory"

// The memories a witness input may name. The fixed memory gives every
// span contents of its own, so on it two spans are equal nowhere but by
// chance and no element is zero or all ones but by chance; the others
// are the contents a body's comparisons turn on
// (docs/spec/94-assembler.md §9, "The contents of a witness's spans").
const (
	memoryFixed  = iota // elementValue: each span its own mix
	memoryShared        // every span the same mix: equal spans
	memoryZero          // every element zero
	memoryOnes          // every element all ones
	memoryPrefix        // the first three elements shared, then each span its own
	memoryKinds
)

var memoryNames = [memoryKinds]string{"", "every span the same contents", "every element zero", "every element all ones", "the spans equal in their first three elements"}

// witnessElement is element k of a span under a witness input: the fixed
// memory, or the memory the input names. Every concrete read of an
// element goes through it, on both sides, so the two runs of one input
// read one memory; an input that names none (and a nil one) reads the
// fixed memory, as every input did before.
func witnessElement(env map[string]uint64, span string, k uint64, width int) uint64 {
	switch env[witnessMemoryKey] {
	case memoryShared:
		return elementValue("", k, width)
	case memoryZero:
		return 0
	case memoryOnes:
		return mask(width)
	case memoryPrefix:
		if k < 3 {
			return elementValue("", k, width)
		}
	}
	return elementValue(span, k, width)
}

// elementParam decodes an element parameter name v[k].
func elementParam(name string) (span string, k uint64, ok bool) {
	open := strings.IndexByte(name, '[')
	if open <= 0 {
		return "", 0, false
	}
	close := strings.IndexByte(name[open:], ']')
	if close < 0 {
		return "", 0, false
	}
	close += open
	index, err := strconv.ParseUint(name[open+1:close], 10, 64)
	if err != nil {
		return "", 0, false
	}
	// A record span's leaf: `v[k].f` is element k of the memory `v.f`
	// (docs/spec/94-assembler.md §9); the suffix names the leaf.
	return name[:open] + name[close+1:], index, true
}

// recordSpanArg is a span parameter of records: the element size and the
// record's scalar leaves, offsets relative to the element, names starting
// with the dot (`.f`, `.a.b`, `.buf[2]`).
type recordSpanArg struct {
	// elem is the element type's name, so the Oak side can build the
	// element as a value from the type's shape (recordSpanElementValue).
	elem              string
	size              int64
	leaves            []compositeLeaf
	leavesByPlace     map[recordSpanLeafPlace]int
	leavesByName      map[string]int
	arraysByOffset    map[int64]recordSpanArrayField
	arraysByName      map[string]recordSpanArrayField
	memoryFields      []recordSpanMemoryField
	memoryFieldByName map[string]int
}

type recordSpanLeafPlace struct {
	offset int64
	size   int64
}

type recordSpanArrayField struct {
	prefix string
	length int64
	stride int64
	first  compositeLeaf
}

type recordSpanMemoryField struct {
	name  string
	width int
}

// newRecordSpanArg indexes a record span's enumerated leaves once. Large
// array fields (the OS pilot's 49,152-entry page arena) otherwise made every
// machine load/store and every Oak field access scan all leaves again while
// the optimizer validated its candidates. The maps are immutable after this
// constructor and are shared read-only by copied verifier states.
func newRecordSpanArg(size int64, leaves []compositeLeaf) recordSpanArg {
	arg := recordSpanArg{
		size:              size,
		leaves:            leaves,
		leavesByPlace:     make(map[recordSpanLeafPlace]int, len(leaves)),
		leavesByName:      make(map[string]int, len(leaves)),
		arraysByOffset:    map[int64]recordSpanArrayField{},
		arraysByName:      map[string]recordSpanArrayField{},
		memoryFieldByName: map[string]int{},
	}
	var arrayOrder []string
	for i, leaf := range leaves {
		cellSize := int64(leaf.width+7) / 8
		if leaf.width == 1 {
			cellSize = 4 // Bool occupies the C enum's four-byte cell.
		}
		place := recordSpanLeafPlace{offset: leaf.offset, size: cellSize}
		if _, exists := arg.leavesByPlace[place]; !exists {
			// Overlapping union payloads keep compositeLeaves' first match,
			// as the former linear lookup did.
			arg.leavesByPlace[place] = i
		}
		if _, exists := arg.leavesByName[leaf.name]; !exists {
			arg.leavesByName[leaf.name] = i
		}

		memory := leaf.name
		if field, _, isElement := recordSpanArrayElement(memory); isElement {
			memory = field
		}
		if at, exists := arg.memoryFieldByName[memory]; exists {
			// Preserve memoryWidths' last-leaf behavior for a composite shape
			// with several leaves under one memory name.
			arg.memoryFields[at].width = leaf.width
		} else {
			arg.memoryFieldByName[memory] = len(arg.memoryFields)
			arg.memoryFields = append(arg.memoryFields, recordSpanMemoryField{name: memory, width: leaf.width})
		}

		prefix, k, isArray := recordSpanArrayElement(leaf.name)
		if !isArray {
			continue
		}
		field, exists := arg.arraysByName[prefix]
		if !exists {
			field = recordSpanArrayField{prefix: prefix}
			arrayOrder = append(arrayOrder, prefix)
		}
		field.length++
		switch k {
		case 0:
			field.first = leaf
			// A default for a one-element array, whose stride no address
			// can observe; element one below gives the real one.
			field.stride = cellSize
		case 1:
			// The distance between the same field of two elements: the
			// element's own size, which for an array of records is the
			// record's, not the leaf's cell.
			if step := leaf.offset - field.first.offset; step > 0 {
				field.stride = step
			}
		}
		arg.arraysByName[prefix] = field
	}
	for _, prefix := range arrayOrder {
		field := arg.arraysByName[prefix]
		if field.stride == 0 {
			continue
		}
		if _, exists := arg.arraysByOffset[field.first.offset]; !exists {
			arg.arraysByOffset[field.first.offset] = field
		}
	}
	return arg
}

// recordSpanArrayElement reads a leaf name that is element k of an array
// field: `.entries[7]` for an array of scalars, and `.surfaces[7].x` for
// an array whose elements are records, whose leaves carry the field path
// after the index. The field it names is the name with the index taken
// out — `.entries` and `.surfaces.x` — so one array of records yields one
// memory per leaf of its element type, each holding that field across
// every element.
func recordSpanArrayElement(name string) (prefix string, k int64, ok bool) {
	open := strings.IndexByte(name, '[')
	if open <= 0 {
		return "", 0, false
	}
	close := strings.IndexByte(name[open:], ']')
	if close < 0 {
		return "", 0, false
	}
	close += open
	index, err := strconv.ParseInt(name[open+1:close], 10, 64)
	if err != nil {
		return "", 0, false
	}
	suffix := name[close+1:]
	// A second index would be an array of arrays, which the leaves do not
	// name and this model does not carry.
	if strings.IndexByte(suffix, '[') >= 0 {
		return "", 0, false
	}
	return name[:open] + suffix, index, true
}

// recordSpanOf recognizes `[*]T` / `[]T` with T a composite of the
// function: isRecordSpan says the shape matched, ok that the leaves model
// it.
func recordSpanOf(comps map[string]Composite, typ ast.Expression) (arg recordSpanArg, reason string, isRecordSpan, ok bool) {
	indexExpr, isIndex := typ.(*ast.IndexExpression)
	if !isIndex || indexExpr.Dot {
		return recordSpanArg{}, "", false, false
	}
	marker, isMarker := indexExpr.Index.(*ast.Identifier)
	if !isMarker || (marker.Value != "*" && marker.Value != "") {
		return recordSpanArg{}, "", false, false
	}
	name := typeText(indexExpr.Left)
	comp, isComposite := comps[name]
	if !isComposite || comp.Size <= 0 {
		return recordSpanArg{}, "", false, false
	}
	leaves, reason, ok := compositeLeaves(comps, name, "", 0, nil)
	if !ok {
		return recordSpanArg{}, reason, true, false
	}
	arg = newRecordSpanArg(comp.Size, leaves)
	arg.elem = name
	return arg, "", true, true
}

// leafAt is the leaf at an offset with a width in bytes (a Bool leaf is
// one bit in its 4-byte cell).
func (arg recordSpanArg) leafAt(offset, size int64) (compositeLeaf, bool) {
	at, ok := arg.leavesByPlace[recordSpanLeafPlace{offset: offset, size: size}]
	if !ok {
		return compositeLeaf{}, false
	}
	return arg.leaves[at], true
}

// leafStartingAt is the leaf whose cell begins at an offset, with the
// cell's size in bytes: the places are keyed by both, so the cell sizes
// a layout uses are tried in turn.
func (arg recordSpanArg) leafStartingAt(offset int64) (compositeLeaf, int64, bool) {
	for _, cell := range [...]int64{1, 2, 4, 8} {
		if leaf, ok := arg.leafAt(offset, cell); ok {
			return leaf, cell, true
		}
	}
	return compositeLeaf{}, 0, false
}

// tileLeaves lists the leaves whose cells tile [offset, offset+size)
// exactly, each with its own offset. An access wider than one leaf — the
// eight bytes of a two-word record read as a value, or the pair a
// whole-element assignment stores — is that element's fields side by
// side, and is modeled as them. A range the leaves do not cover exactly,
// in whole cells and with nothing left over, is refused: a partial or
// straddling access is not a field access and must not be read as one.
func (arg recordSpanArg) tileLeaves(offset, size int64) ([]compositeLeaf, []int64, bool) {
	if size <= 0 || size > 8 {
		return nil, nil, false
	}
	var leaves []compositeLeaf
	var cells []int64
	for at := offset; at < offset+size; {
		leaf, cell, found := arg.leafStartingAt(at)
		if !found || cell <= 0 || at+cell > offset+size {
			return nil, nil, false
		}
		leaves = append(leaves, leaf)
		cells = append(cells, at-offset)
		at += cell
	}
	if len(leaves) < 2 {
		return nil, nil, false // one leaf is the ordinary case
	}
	return leaves, cells, true
}

// leafCovers reports a byte inside some leaf's cell.
func (arg recordSpanArg) leafCovers(at int64) bool {
	for place := range arg.leavesByPlace {
		if place.offset <= at && at < place.offset+place.size {
			return true
		}
	}
	return false
}

// tileLeavesOrPadding is tileLeaves for a load that may also cover the
// element's padding: a whole-record copy reads `alive: u8` at 8 and
// `hue: u32` at 12 as one word with the three bytes between. A byte no
// leaf's cell covers is padding, returned as a gap; a byte inside a
// cell that does not start it still refuses, so a partial or straddling
// field access is never read as a field.
func (arg recordSpanArg) tileLeavesOrPadding(offset, size int64) ([]compositeLeaf, []int64, [][2]int64, bool) {
	if size <= 0 || size > 8 {
		return nil, nil, nil, false
	}
	var leaves []compositeLeaf
	var cells []int64
	var gaps [][2]int64
	for at := offset; at < offset+size; {
		if leaf, cell, found := arg.leafStartingAt(at); found && cell > 0 && at+cell <= offset+size {
			leaves = append(leaves, leaf)
			cells = append(cells, at-offset)
			at += cell
			continue
		}
		if arg.leafCovers(at) {
			return nil, nil, nil, false
		}
		start := at
		for at < offset+size && !arg.leafCovers(at) {
			if _, _, found := arg.leafStartingAt(at); found {
				break
			}
			at++
		}
		gaps = append(gaps, [2]int64{start - offset, at - start})
	}
	if len(leaves) == 0 || (len(leaves) < 2 && len(gaps) == 0) {
		return nil, nil, nil, false // one leaf alone is the ordinary case
	}
	return leaves, cells, gaps, true
}

// arrayFieldAt is the array field starting at an offset — its leaf-name
// prefix (`.entries`), its length, and its element stride — read off the
// enumerated leaves `.entries[0]`, `.entries[1]`, ….
func (arg recordSpanArg) arrayFieldAt(offset int64) (prefix string, length, stride int64, ok bool) {
	field, ok := arg.arraysByOffset[offset]
	if !ok {
		return "", 0, 0, false
	}
	return field.prefix, field.length, field.stride, true
}

// memories lists the span's per-leaf memories: `v.f` for each scalar
// leaf outside an array field, `v.a` for each array field — the names the
// write logs and the loop memory markers use.
func (arg recordSpanArg) memories(span string) []string {
	out := make([]string, len(arg.memoryFields))
	for i, field := range arg.memoryFields {
		out[i] = span + field.name
	}
	return out
}

// arrayElementLeaf reports a leaf that is element k of an array field
// (`.entries[7]`): the field's memory prefix, k, and the field's length —
// such a leaf lives in the array's memory at the linear index i·N + k, as
// an element read by a register does.
func (arg recordSpanArg) arrayElementLeaf(leaf compositeLeaf) (prefix string, k, length int64, ok bool) {
	prefix, k, ok = recordSpanArrayElement(leaf.name)
	if !ok {
		return "", 0, 0, false
	}
	field, found := arg.arraysByName[prefix]
	if !found {
		return "", 0, 0, false
	}
	return prefix, k, field.length, true
}

// leafMemory is the memory and index a leaf of element `index` lives at:
// its own memory `v.f` at index, or — an element of an array field — the
// field's memory `v.a` at the linear index i·N + k.
func (arg recordSpanArg) leafMemory(span string, index *term, leaf compositeLeaf) (memory, leafName string, at *term) {
	if prefix, k, length, isElement := arg.arrayElementLeaf(leaf); isElement {
		linear := binaryTerm("add", binaryTerm("mul", truncate(index, 32), constTerm(uint64(length), 32)), constTerm(uint64(k), 32))
		return span + prefix, prefix, linear
	}
	// The payloads of a union's variants share their bytes: the leaves of
	// one place and one width have one memory, named for the first, which
	// is the leaf a machine access at the place finds (leafAt).
	if first, shared := arg.leafAt(leaf.offset, leafBytes(leaf)); shared && first.width == leaf.width {
		leaf = first
	}
	return span + leaf.name, leaf.name, truncate(index, 32)
}

// memoryWidths maps each per-leaf memory of the span (memories) to its
// element width.
func (arg recordSpanArg) memoryWidths(span string) map[string]int {
	out := make(map[string]int, len(arg.memoryFields))
	for _, field := range arg.memoryFields {
		out[span+field.name] = field.width
	}
	return out
}

func (arg recordSpanArg) leafNamed(name string) (compositeLeaf, bool) {
	at, ok := arg.leavesByName[name]
	if !ok {
		return compositeLeaf{}, false
	}
	return arg.leaves[at], true
}

func (arg recordSpanArg) arrayNamed(name string) (recordSpanArrayField, bool) {
	field, ok := arg.arraysByName[name]
	return field, ok
}

func (arg recordSpanArg) memoryWidth(name string) (int, bool) {
	at, ok := arg.memoryFieldByName[name]
	if !ok {
		return 0, false
	}
	return arg.memoryFields[at].width, true
}

// recordFieldTerm is a record span's leaf at an element index: the
// parameter `v[k].f` for a constant index (its witness value the memory
// `v.f` at k), else a select over that memory.
func recordFieldTerm(span string, index *term, leafName string, width int, concrete map[string]uint64) *term {
	memory := span + leafName
	if index.kind == termConst {
		k := index.value & mask(32)
		if concrete != nil {
			return constTerm(witnessElement(concrete, memory, k, width), width)
		}
		return paramTerm(spanElemName(span, int64(k))+leafName, width)
	}
	return &term{kind: termSelect, width: width, name: memory, left: canonicalIndex(index)}
}

// recordElementOf recognizes a record span element's address: `&v` plus
// the index scaled by the element size — a shift for a power-of-two
// stride, the product of the umaddl otherwise — with any constant offsets
// gathered; also `&v + K` with a constant element. Reports the span, the
// element index, and the byte offset inside the element.
// scaledIndexOf reads `i << k` or `i * c` as a factor and an index.
func scaledIndexOf(t *term) (factor int64, index *term, ok bool) {
	if t == nil || t.kind != termBinary {
		return 0, nil, false
	}
	switch {
	case t.op == "shl" && t.right.kind == termConst && t.right.value < 32:
		return int64(1) << t.right.value, t.left, true
	case t.op == "mul" && t.right.kind == termConst:
		return int64(t.right.value), t.left, true
	case t.op == "mul" && t.left.kind == termConst:
		return int64(t.left.value), t.right, true
	}
	return 0, nil, false
}

// recordNestedElementOf reads the address of a field of an element of an
// array field of a record span element — `s[d].surfaces[i].x`. The
// lowering materializes both indices into the base, so the address is a
// sum of the span base, `d` scaled by the record's size, `i` scaled by
// the array element's size, and the constant offset of the field within
// the element; the addressing mode carries none of it. recordElementOf
// peels one scaled index and stops, so this flattens the sum instead and
// classifies the two scaled terms by their factors.
func (x *pathExecutor) recordNestedElementOf(address *term, extra int64) (span string, record, elem *term, offset int64, ok bool) {
	var parts []*term
	var walk func(*term)
	walk = func(t *term) {
		if t != nil && t.kind == termBinary && t.op == "add" {
			walk(t.left)
			walk(t.right)
			return
		}
		parts = append(parts, t)
	}
	walk(address)
	offset = extra
	var scaled []*term
	found := false
	for _, p := range parts {
		if p == nil {
			return "", nil, nil, 0, false
		}
		if p.kind == termConst {
			offset += int64(p.value)
			continue
		}
		if param, baseOffset, isBase := spanBaseOf(p); isBase && !found {
			span, found = param, true
			offset += baseOffset
			continue
		}
		scaled = append(scaled, p)
	}
	if !found || len(scaled) != 2 || offset < 0 {
		return "", nil, nil, 0, false
	}
	arg, isRecord := x.recordSpans[span]
	if !isRecord || arg.size <= 0 {
		return "", nil, nil, 0, false
	}
	// One term is the record index at the record's size; the other is the
	// element index, whose factor the array field below must confirm.
	for _, order := range [][2]*term{{scaled[0], scaled[1]}, {scaled[1], scaled[0]}} {
		factor, idx, isScaled := scaledIndexOf(order[0])
		if !isScaled || factor != arg.size {
			continue
		}
		step, inner, isInner := scaledIndexOf(order[1])
		if !isInner {
			continue
		}
		_, _, stride, isArray := arg.arrayFieldAt(offset)
		if !isArray || stride != step {
			continue
		}
		return span, idx, inner, offset, true
	}
	return "", nil, nil, 0, false
}

func (x *pathExecutor) recordElementOf(address *term, extra int64) (span string, index *term, offset int64, ok bool) {
	t := address
	offset = extra
	for t != nil && t.kind == termBinary && t.op == "add" && (t.left.kind == termConst || t.right.kind == termConst) {
		if t.right.kind == termConst {
			offset += int64(t.right.value)
			t = t.left
		} else {
			offset += int64(t.left.value)
			t = t.right
		}
	}
	if param, baseOffset, isBase := spanBaseOf(t); isBase {
		arg, isRecord := x.recordSpans[param]
		if !isRecord {
			return "", nil, 0, false
		}
		total := baseOffset + offset
		if total < 0 {
			return "", nil, 0, false
		}
		return param, constTerm(uint64(total/arg.size), 32), total % arg.size, true
	}
	if t == nil || t.kind != termBinary || t.op != "add" {
		return "", nil, 0, false
	}
	for _, sides := range [][2]*term{{t.left, t.right}, {t.right, t.left}} {
		param, baseOffset, isBase := spanBaseOf(sides[0])
		if !isBase {
			continue
		}
		arg, isRecord := x.recordSpans[param]
		if !isRecord {
			return "", nil, 0, false
		}
		scaled := sides[1]
		var idx *term
		switch {
		case scaled.kind == termBinary && scaled.op == "shl" && scaled.right.kind == termConst && int64(1)<<scaled.right.value == arg.size:
			idx = scaled.left
		case scaled.kind == termBinary && scaled.op == "mul" && scaled.right.kind == termConst && int64(scaled.right.value) == arg.size:
			idx = scaled.left
		case scaled.kind == termBinary && scaled.op == "mul" && scaled.left.kind == termConst && int64(scaled.left.value) == arg.size:
			idx = scaled.right
		case arg.size == 1:
			idx = scaled
		default:
			return "", nil, 0, false
		}
		total := baseOffset + offset
		if total < 0 || total >= arg.size {
			return "", nil, 0, false
		}
		return param, truncate(idx, 32), total, true
	}
	return "", nil, 0, false
}

// recordSpanStore executes a store through a record span element's
// address: the leaf at the offset (or the array field's element at the
// linear index) takes the value in its memory's write log, as a scalar
// span's element does (asm/effects.go). Reports whether the store was
// through a record span.
func (x *pathExecutor) recordSpanStore(instr Instruction, mem Memory, base *term, state *symbolicState) (handled bool, reason string, ok bool) {
	if len(x.recordSpans) == 0 || mem.Mode != MemOffset {
		return false, "", false
	}
	span, index, offset, isElement := x.recordElementOf(base, mem.Offset)
	nested, record, elem, fieldAt, isNested := "", (*term)(nil), (*term)(nil), int64(0), false
	if !isElement {
		// Both indices in the base (recordNestedElementOf), the writer's
		// counterpart of the nested load.
		nested, record, elem, fieldAt, isNested = x.recordNestedElementOf(base, mem.Offset)
		if !isNested {
			return false, "", false
		}
	}
	// A pair store writes two registers at consecutive addresses: each
	// goes to the leaves its own bytes cover, the second at the first's
	// width further in. A whole element of four words or more is spelled
	// this way.
	if len(instr.Operands) == 3 {
		first, okFirst := instr.Operands[0].(Register)
		second, okSecond := instr.Operands[1].(Register)
		if !okFirst || !okSecond || first.Class == ClassV || second.Class == ClassV {
			return true, "a vector-register pair store to a record span", false
		}
		if widthOf(first.Class) != widthOf(second.Class) {
			return true, "a pair store of registers of different widths", false
		}
		width := int64(widthOf(first.Class)) / 8
		if width <= 0 {
			return true, "a pair store of registers of no width", false
		}
		name, from, arg, place := span, offset, x.recordSpans[span], leafPlacer(nil)
		if isNested {
			arg, name, from = x.recordSpans[nested], nested, fieldAt
			place = arrayLeafPlacer(arg, nested, record, elem)
		} else {
			place = spanLeafPlacer(arg, span, index)
		}
		for k, src := range [2]Register{first, second} {
			value, okValue := state.read(src)
			if !okValue {
				return true, "unbound register read", false
			}
			at := from + int64(k)*width
			if leaf, isLeaf := arg.leafAt(at, width); isLeaf {
				memory, _, idx, okPlace := place(leaf)
				if !okPlace {
					return true, fmt.Sprintf("a %d-byte store at offset %d of a %s element, which no memory holds", width, at, name), false
				}
				state.writes = appendWrite(state.writes, memory, idx, truncate(value, leaf.width), nil)
				continue
			}
			if !x.recordSpanWideWrite(arg, place, at, width, value, state) {
				return true, fmt.Sprintf("a %d-byte store at offset %d of a %s element, which is no field", width, at, name), false
			}
		}
		return true, "", true
	}
	if len(instr.Operands) != 2 {
		return true, "a store to a record span with an unexpected shape", false
	}
	src, isReg := instr.Operands[0].(Register)
	if !isReg || src.Class == ClassV {
		return true, "a vector-register store to a record span", false
	}
	if isNested {
		arg := x.recordSpans[nested]
		size := memorySize(instr.Mnemonic, src.Class)
		value, okValue := state.read(src)
		if !okValue {
			return true, "unbound register read", false
		}
		prefix, length, _, isArray := arg.arrayFieldAt(fieldAt)
		if !isArray {
			return true, fmt.Sprintf("a store through %s at offset %d, which starts no array field", nested, fieldAt), false
		}
		leaf, isLeaf := arg.leafAt(fieldAt, size)
		if !isLeaf {
			if x.recordSpanWideWrite(arg, arrayLeafPlacer(arg, nested, record, elem), fieldAt, size, value, state) {
				return true, "", true
			}
			return true, fmt.Sprintf("a %d-byte store at offset %d of a %s element, which is no field", size, fieldAt, nested), false
		}
		linear := binaryTerm("add", binaryTerm("mul", truncate(record, 32), constTerm(uint64(length), 32)), truncate(elem, 32))
		state.writes = appendWrite(state.writes, nested+prefix, linear, truncate(value, leaf.width), nil)
		return true, "", true
	}
	arg := x.recordSpans[span]
	size := memorySize(instr.Mnemonic, src.Class)
	value, okValue := state.read(src)
	if !okValue {
		return true, "unbound register read", false
	}
	if mem.Index != nil {
		prefix, length, stride, isArray := arg.arrayFieldAt(offset)
		if !isArray {
			return true, fmt.Sprintf("an indexed store through %s at offset %d, which starts no array field", span, offset), false
		}
		if int64(1)<<uint(mem.Shift) != stride || size != stride {
			return true, fmt.Sprintf("an indexed store through %s%s whose scale is not the element size", span, prefix), false
		}
		j, okJ := state.read(*mem.Index)
		if !okJ {
			return true, "unbound register read", false
		}
		leaf, _ := arg.leafAt(offset, stride)
		linear := binaryTerm("add", binaryTerm("mul", truncate(index, 32), constTerm(uint64(length), 32)), truncate(j, 32))
		state.writes = appendWrite(state.writes, span+prefix, linear, truncate(value, leaf.width), nil)
		return true, "", true
	}
	leaf, isLeaf := arg.leafAt(offset, size)
	if !isLeaf {
		// Wider than one leaf: the fields it covers take their own bytes.
		if x.recordSpanWideWrite(arg, spanLeafPlacer(arg, span, index), offset, size, value, state) {
			return true, "", true
		}
		return true, fmt.Sprintf("a %d-byte store at offset %d of a %s element, which is no field", size, offset, span), false
	}
	memory, _, at := arg.leafMemory(span, index, leaf)
	state.writes = appendWrite(state.writes, memory, at, truncate(value, leaf.width), nil)
	return true, "", true
}

// recordSpanLoad executes a load through a record span element's address:
// a scalar leaf at the offset, or — with a register index — an element of
// an array field, the select over `v.f` at the linear index i*N + j.
// Reports whether the load was through a record span.
// leafPlacer says where a leaf of the addressed element lives: its
// memory, the name the Oak side gives it, and the index within that
// memory. The two addressings differ only here — an element of the span
// indexes by the element, and an element of an array field of records by
// the linear index over both — so the wide read and write take it as a
// parameter rather than knowing either.
type leafPlacer func(compositeLeaf) (memory, leafName string, index *term, ok bool)

// spanLeafPlacer places a leaf of the span's element at index.
func spanLeafPlacer(arg recordSpanArg, span string, index *term) leafPlacer {
	return func(leaf compositeLeaf) (string, string, *term, bool) {
		memory, name, at := arg.leafMemory(span, index, leaf)
		return memory, name, at, true
	}
}

// arrayLeafPlacer places a leaf of element elem of an array field of
// records, in record record: the leaf's name carries the element the
// layout enumerated, and the symbolic index replaces it.
func arrayLeafPlacer(arg recordSpanArg, span string, record, elem *term) leafPlacer {
	return func(leaf compositeLeaf) (string, string, *term, bool) {
		prefix, _, length, isElement := arg.arrayElementLeaf(leaf)
		if !isElement {
			return "", "", nil, false
		}
		linear := binaryTerm("add", binaryTerm("mul", truncate(record, 32), constTerm(uint64(length), 32)), truncate(elem, 32))
		return span + prefix, prefix, linear, true
	}
}

// recordSpanWideValue reads an access wider than one leaf as the leaves
// it covers, packed in layout order: the little-endian byte order the
// machine loaded them in.
func (x *pathExecutor) recordSpanWideValue(arg recordSpanArg, span string, place leafPlacer, offset, size int64, state *symbolicState) (*term, int, bool) {
	leaves, at, gaps, tiled := arg.tileLeavesOrPadding(offset, size)
	if !tiled {
		return nil, 0, false
	}
	width := int(size) * 8
	var value *term
	// Padding holds whatever the bytes held: a fresh value per gap, so
	// the proof holds whatever they are (a witness run reads zeros).
	for _, gap := range gaps {
		bits := int(gap[1]) * 8
		pad := constTerm(0, bits)
		if !x.concrete {
			pad = x.freshLane(span+"#pad", bits)
		}
		shifted := binaryTerm("shl", zeroExtend(pad, width), constTerm(uint64(gap[0]*8), width))
		if value == nil {
			value = shifted
		} else {
			value = binaryTerm("or", value, shifted)
		}
	}
	for i, leaf := range leaves {
		memory, leafName, idx, okPlace := place(leaf)
		if !okPlace {
			return nil, 0, false
		}
		part := x.spanReader.memoryAt(state.writes[memory], idx, recordFieldTerm(span, idx, leafName, leaf.width, x.env))
		shifted := binaryTerm("shl", zeroExtend(part, width), constTerm(uint64(at[i]*8), width))
		if value == nil {
			value = shifted
			continue
		}
		value = binaryTerm("or", value, shifted)
	}
	return value, width, value != nil
}

// recordSpanWideWrite splits a value wider than one leaf across the
// leaves it covers, each taking its own bytes, under the same exact
// tiling the wide read requires: a byte no leaf covers is not a field,
// and writing through it would put something where the Oak side has
// nothing.
func (x *pathExecutor) recordSpanWideWrite(arg recordSpanArg, place leafPlacer, offset, size int64, value *term, state *symbolicState) bool {
	leaves, at, tiled := arg.tileLeaves(offset, size)
	if !tiled {
		return false
	}
	width := int(size) * 8
	for i, leaf := range leaves {
		memory, _, idx, okPlace := place(leaf)
		if !okPlace {
			return false
		}
		part := binaryTerm("shr", zeroExtend(value, width), constTerm(uint64(at[i]*8), width))
		state.writes = appendWrite(state.writes, memory, idx, truncate(part, leaf.width), nil)
	}
	return true
}

func (x *pathExecutor) recordSpanLoad(instr Instruction, dest Register, mem Memory, base *term, state *symbolicState) (handled bool, reason string, ok bool) {
	if len(x.recordSpans) == 0 || mem.Mode != MemOffset {
		return false, "", false
	}
	span, index, offset, isElement := x.recordElementOf(base, mem.Offset)
	if !isElement {
		// Both indices in the base: a field of an element of an array
		// field (`s[d].surfaces[i].x`).
		nested, record, elem, at, isNested := x.recordNestedElementOf(base, mem.Offset)
		if !isNested {
			return false, "", false
		}
		arg := x.recordSpans[nested]
		size := memorySize(instr.Mnemonic, dest.Class)
		prefix, length, _, isArray := arg.arrayFieldAt(at)
		if !isArray {
			return true, fmt.Sprintf("a load through %s at offset %d, which starts no array field", nested, at), false
		}
		leaf, isLeaf := arg.leafAt(at, size)
		if !isLeaf {
			// Wider than one leaf: the element's fields side by side.
			if packed, _, isWide := x.recordSpanWideValue(arg, nested, arrayLeafPlacer(arg, nested, record, elem), at, size, state); isWide {
				state.write(dest, zeroExtend(packed, widthOf(dest.Class)))
				return true, "", true
			}
			return true, fmt.Sprintf("a %d-byte load at offset %d of a %s element, which is no field", size, at, nested), false
		}
		linear := binaryTerm("add", binaryTerm("mul", truncate(record, 32), constTerm(uint64(length), 32)), truncate(elem, 32))
		value := x.spanReader.memoryAt(state.writes[nested+prefix], linear, recordFieldTerm(nested, linear, prefix, leaf.width, x.env))
		if isSignExtendingLoad(instr.Mnemonic) && leaf.width == int(size)*8 {
			state.write(dest, extendTerm(value, leaf.width, widthOf(dest.Class), true))
		} else {
			state.write(dest, zeroExtend(value, widthOf(dest.Class)))
		}
		return true, "", true
	}
	arg := x.recordSpans[span]
	size := memorySize(instr.Mnemonic, dest.Class)
	var value *term
	var leafWidth int
	var signed bool
	if mem.Index != nil {
		prefix, length, stride, isArray := arg.arrayFieldAt(offset)
		if !isArray {
			return true, fmt.Sprintf("an indexed load through %s at offset %d, which starts no array field", span, offset), false
		}
		if int64(1)<<uint(mem.Shift) != stride || size != stride {
			return true, fmt.Sprintf("an indexed load through %s.%s whose scale is not the element size", span, prefix), false
		}
		j, okJ := state.read(*mem.Index)
		if !okJ {
			return true, "unbound register read", false
		}
		leaf, _ := arg.leafAt(offset, stride)
		leafWidth, signed = leaf.width, leaf.signed
		linear := binaryTerm("add", binaryTerm("mul", truncate(index, 32), constTerm(uint64(length), 32)), truncate(j, 32))
		value = x.spanReader.memoryAt(state.writes[span+prefix], linear, recordFieldTerm(span, linear, prefix, leafWidth, x.env))
	} else {
		leaf, isLeaf := arg.leafAt(offset, size)
		if !isLeaf {
			// Wider than one leaf: the fields it covers, side by side.
			if packed, w, isWide := x.recordSpanWideValue(arg, span, spanLeafPlacer(arg, span, index), offset, size, state); isWide {
				state.write(dest, zeroExtend(packed, widthOf(dest.Class)))
				_ = w
				return true, "", true
			}
			return true, fmt.Sprintf("a %d-byte load at offset %d of a %s element, which is no field", size, offset, span), false
		}
		leafWidth, signed = leaf.width, leaf.signed
		memory, leafName, at := arg.leafMemory(span, index, leaf)
		value = x.spanReader.memoryAt(state.writes[memory], at, recordFieldTerm(span, at, leafName, leafWidth, x.env))
	}
	_ = signed
	if isSignExtendingLoad(instr.Mnemonic) && leafWidth == int(size)*8 {
		state.write(dest, extendTerm(value, leafWidth, widthOf(dest.Class), true))
	} else {
		state.write(dest, zeroExtend(value, widthOf(dest.Class)))
	}
	return true, "", true
}

// term is a fixed-width bitvector expression. Large verifier runs build
// millions of nodes. Keep the pointers together and pack the small fields.
type term struct {
	name  string // termParam
	op    string // termBinary operator or termCmp condition code
	left  *term
	right *term
	cond  *term   // termIte
	args  []*term // termApply, in semantic argument order
	value uint64  // termConst (already masked to width)
	width int
	// declared is a parameter's input width when read at another width.
	// Zero means the width of the node.
	declared int
	// The known-bits memo (knownBits, asm/floats_ops.go).
	kbValue uint64
	kbKnown uint64
	// id is the one-based termEvaluator index. The witness pass sets it
	// before the variable orders' goroutines start reading the terms.
	id int32
	// sigBits is the memoized significant-bit count plus one (at most 65).
	sigBits uint8
	kind    termKind
	// kbDone is the known-bits memo's ready flag, published after
	// kbValue/kbKnown. It is atomic: the variable orders race over the
	// same terms (raceSmallest), so a term's memo may be filled by more
	// than one order at once.
	kbDone uint32
}

// A rewritten term has a new evaluator identity and operand-dependent facts.
func (t *term) copyForRewrite() term {
	out := *t
	out.id, out.sigBits, out.kbDone = 0, 0, 0
	return out
}

// conditionHolds is the ARM condition-code semantics over the NZCV flags
// (Oak.AssemblerSemantics.Cond.holds). The flags come from a subtraction
// (`cmp`/`subs`: the flags of left - right) or, when the code carries the
// `add:` prefix, from an addition (`adds`: the flags of left + right): N is
// the result's sign, Z its zero test, C the carry out (for a subtraction,
// "no borrow"), V the signed overflow. Every code reads those four bits.
var verifiableConditions = map[string]bool{"eq": true, "ne": true, "hs": true, "cs": true, "lo": true, "cc": true, "hi": true, "ls": true, "ge": true, "lt": true, "gt": true, "le": true, "mi": true, "pl": true, "vs": true, "vc": true}

// negatedCondition is the code that holds exactly when its argument does not.
var negatedCondition = map[string]string{"eq": "ne", "ne": "eq", "hs": "lo", "cs": "lo", "lo": "hs", "cc": "hs", "hi": "ls", "ls": "hi", "ge": "lt", "lt": "ge", "gt": "le", "le": "gt", "mi": "pl", "pl": "mi", "vs": "vc", "vc": "vs"}

// splitFlagsKind separates the `add:` prefix from a condition code.
func splitFlagsKind(code string) (kind string, bare string) {
	if colon := strings.IndexByte(code, ':'); colon > 0 {
		return code[:colon], code[colon+1:]
	}
	return "", code
}

func conditionHolds(code string, left, right uint64, width int) bool {
	kind, bare := splitFlagsKind(code)
	m := mask(width)
	l, r := left&m, right&m
	top := uint(width - 1)
	var result uint64
	var c, v bool
	lm, rm := l>>top&1, r>>top&1
	switch kind {
	case "add":
		sum, carry := bits.Add64(l, r, 0)
		result = sum & m
		if width < 64 {
			c = sum>>uint(width)&1 == 1
		} else {
			c = carry == 1
		}
		v = lm == rm && result>>top&1 != lm
	case "and":
		result = l & r // tst: C and V are cleared
	default:
		result = (l - r) & m
		c = l >= r // no borrow
		v = lm != rm && result>>top&1 != lm
	}
	n := result>>top&1 == 1
	z := result == 0
	return conditionFromFlags(bare, n, z, c, v)
}

// conditionFromFlags is the ARM condition table.
func conditionFromFlags(code string, n, z, c, v bool) bool {
	switch code {
	case "al", "nv":
		return true // A64's 1111 condition is not inverted by ConditionHolds.
	case "eq":
		return z
	case "ne":
		return !z
	case "hs", "cs":
		return c
	case "lo", "cc":
		return !c
	case "mi":
		return n
	case "pl":
		return !n
	case "vs":
		return v
	case "vc":
		return !v
	case "hi":
		return c && !z
	case "ls":
		return !c || z
	case "ge":
		return n == v
	case "lt":
		return n != v
	case "gt":
		return !z && n == v
	case "le":
		return z || n != v
	}
	return false
}

// flagsCondition is the condition term for a code read from the flags a
// cmp/subs (subtraction) or adds (addition) produced.
func flagsCondition(code string, flags *flagsFact) *term {
	if flags.float {
		if t, ok := floatCondition(code, flags.left, flags.right, flags.width); ok {
			return t
		}
		return paramTerm("fcmp#"+code, 1) // a code without an IEEE reading: an unknown
	}
	bare := code
	if flags.kind != "" {
		code = flags.kind + ":" + code
	}
	compared := cmpTerm(code, flags.left, flags.right)
	if flags.cond == nil {
		return compared
	}
	// ccmp: under the prior condition the flags are the comparison's,
	// otherwise the immediate pattern N=bit3 Z=bit2 C=bit1 V=bit0.
	imm := flags.elseNZCV
	otherwise := conditionFromFlags(bare, imm>>3&1 == 1, imm>>2&1 == 1, imm>>1&1 == 1, imm&1 == 1)
	other := constTerm(0, compared.width)
	if otherwise {
		other = constTerm(1, compared.width)
	}
	return iteTerm(flags.cond, compared, other)
}

// The constructors fold constants: a term over constants is the constant
// its total evaluation yields. Folding is what lets a counted loop decide
// its own exit (the counter's comparison becomes a constant) on both sides.
func unsignedZeroComparison(code string, left, right *term) (uint64, bool) {
	// Prefixed conditions describe flags from an operation other than the
	// ordinary subtraction comparison and do not have these order laws.
	if kind, bare := splitFlagsKind(code); kind == "" {
		switch {
		case left.kind == termConst && left.value == 0 && bare == "ls",
			right.kind == termConst && right.value == 0 && (bare == "hs" || bare == "cs"):
			return 1, true
		case left.kind == termConst && left.value == 0 && bare == "hi",
			right.kind == termConst && right.value == 0 && (bare == "lo" || bare == "cc"):
			return 0, true
		}
	}
	return 0, false
}

// unsignedOrderZeroTest reads an unsigned order against a constant zero
// that is not already a constant (unsignedZeroComparison) as the zero test
// it equals: `x hi 0` and `0 lo x` are `x ne 0`, `x ls 0` and `0 hs x` are
// `x eq 0`. Prefixed conditions are flags of another operation and have no
// such law.
func unsignedOrderZeroTest(code string, left, right *term) (string, *term, bool) {
	if kind, bare := splitFlagsKind(code); kind == "" {
		switch {
		case right.kind == termConst && right.value == 0 && left.kind != termConst:
			switch bare {
			case "hi":
				return "ne", left, true
			case "ls":
				return "eq", left, true
			}
		case left.kind == termConst && left.value == 0 && right.kind != termConst:
			switch bare {
			case "lo", "cc":
				return "ne", right, true
			case "hs", "cs":
				return "eq", right, true
			}
		}
	}
	return "", nil, false
}

func cmpTerm(code string, left, right *term) *term {
	// For EQ and NE, adding a constant sets Z exactly when subtracting
	// its modular negation does. Keep both spellings of a loop guard in
	// the same form (Oak.AssemblerSemantics.cmn_neg_eq_cmp_zero).
	if right.kind == termConst && (code == "add:eq" || code == "add:ne") {
		code = code[len("add:"):]
		right = constTerm(-right.value, left.width)
	}
	// Unsigned zero is the least value at every width. Fold these before
	// either operand is traversed: a loop bound can be a large conditional
	// memory expression, while `0 <= bound` is still unconditionally true.
	if value, ok := unsignedZeroComparison(code, left, right); ok {
		return constTerm(value, left.width)
	}
	// An unsigned order against zero is a zero test: x > 0 is x != 0 and
	// x <= 0 is x == 0 at every width (Oak.AArch64ZeroBranch,
	// positive_iff_nonzero). The lowering branches on such a comparison
	// with CBZ or CBNZ, whose condition is the zero test; one spelling on
	// both sides keeps a guard the Oak body writes `i > 0` the guard the
	// machine's branch records.
	if zeroTest, operand, ok := unsignedOrderZeroTest(code, left, right); ok {
		return cmpTerm(zeroTest, operand, constTerm(0, operand.width))
	}
	if left.kind == termConst && right.kind == termConst {
		// The comparison happens at the operands' width (evalUncached).
		m := mask(left.width)
		if conditionHolds(code, left.value&m, right.value&m, left.width) {
			return constTerm(1, left.width)
		}
		return constTerm(0, left.width)
	}
	t := &term{kind: termCmp, width: left.width, op: code, left: left, right: right}
	if right.kind == termConst && right.value == 0 && (code == "eq" || code == "ne") {
		if distributed, isReduction := zeroTestOfReduction(code, left, left.width); isReduction {
			return distributed
		}
	}
	return t
}

// isLowMask reports whether m is 2^k - 1 for some k.
func isLowMask(m uint64) bool { return m&(m+1) == 0 }

// significantBits bounds the position of a term's highest set bit: its
// width, or less for a masked, compared, or selected value. Terms are
// DAGs (a value read through a chain of summarized stores shares its
// subterms many times over). The term caches bounds through 64 bits.
// Other bounds use a per-call map so shared subterms are visited once.
func significantBits(t *term) int {
	return significantBitsMemo(t, map[*term]int{})
}

func significantBitsMemo(t *term, memo map[*term]int) int {
	if t.sigBits > 0 {
		return int(t.sigBits) - 1
	}
	if n, seen := memo[t]; seen {
		return n
	}
	n := t.width
	switch t.kind {
	case termConst:
		n = bits.Len64(t.value)
	case termParam:
		n = min(t.width, t.declaredWidth()) // a parameter widened past its declared width is zero-extended
	case termCmp:
		n = 1
	case termIte:
		n = min(t.width, max(significantBitsMemo(t.left, memo), significantBitsMemo(t.right, memo)))
	case termBinary:
		switch t.op {
		case "and":
			n = t.width
			if t.right.kind == termConst {
				n = min(n, bits.Len64(t.right.value))
			}
			n = min(n, significantBitsMemo(t.left, memo))
		case "or", "xor":
			n = min(t.width, max(significantBitsMemo(t.left, memo), significantBitsMemo(t.right, memo)))
		}
	}
	if n >= 0 && n <= 64 {
		t.sigBits = uint8(n) + 1
	} else {
		memo[t] = n
	}
	return n
}

// zeroTestOfReduction distributes a zero test over a max or min chain — the
// `umaxv`/`uminv` reductions (asm/verify_vector.go laneReduce), each step
// `ite(l hi r, l, r)` or `ite(l lo r, l, r)` — into per-lane tests, at the
// given width: max(l, r) ≠ 0 ⇔ l ≠ 0 ∨ r ≠ 0, max(l, r) = 0 ⇔ l = 0 ∧ r = 0,
// and dually for min (Oak.NeonSemantics.umaxv_ne_zero_iff,
// umaxv_cmeq_zero_iff). The chain's diagram over sixteen free lanes
// exceeds the node budget; the lane tests are linear. Zero-extensions of
// the chain are looked through; a truncation is not (it drops bits).
func zeroTestOfReduction(code string, t *term, width int) (*term, bool) {
	// Masks that keep every significant bit — a zero-extension, or the
	// lane's extraction from the register it was placed in — do not change
	// the value; they are looked through.
	for t.kind == termBinary && t.op == "and" && t.right.kind == termConst && isLowMask(t.right.value) && significantBits(t.left) <= min(bits.Len64(t.right.value), t.width) {
		t = t.left
	}
	if t.kind != termIte || t.cond.kind != termCmp || (t.cond.op != "hi" && t.cond.op != "lo") || t.cond.left != t.left || t.cond.right != t.right {
		return nil, false
	}
	isMax := t.cond.op == "hi"
	side := func(x *term) *term {
		if distributed, isReduction := zeroTestOfReduction(code, x, width); isReduction {
			return distributed
		}
		return zeroExtend(cmpTerm(code, x, constTerm(0, x.width)), width)
	}
	op := "and"
	if isMax == (code == "ne") {
		op = "or"
	}
	return binaryTerm(op, side(t.left), side(t.right)), true
}

func iteTerm(cond, left, right *term) *term {
	if cond.kind == termConst {
		if cond.value != 0 {
			return left
		}
		return right
	}
	// A conditional takes its first arm for any nonzero condition. Give
	// the symbolic backends a Boolean selector before they read bit zero.
	if cond.width > 1 && cond.kind != termCmp && !booleanValued(cond, map[*term]bool{}) {
		cond = cmpTerm("ne", cond, constTerm(0, cond.width))
	}
	// A conditional inside the first arm of another with the same second
	// arm is one conditional: `c ? (g ? a : d) : d` is `(c and g) ? a : d`.
	// The flag of a joined return is built this way, once for each
	// conditional with a return (`has > i ? (x == i ? 1 : done) : done`),
	// and holding d twice at each made a term whose reading as a tree
	// doubles with every one of them.
	if left.kind == termIte && left.right == right && left.width == right.width {
		return iteTerm(binaryTerm("and", truncate(cond, 1), truncate(left.cond, 1)), left.left, right)
	}
	return &term{kind: termIte, width: left.width, cond: cond, left: left, right: right}
}

func mask(width int) uint64 {
	if width >= 64 {
		return ^uint64(0)
	}
	return (uint64(1) << uint(width)) - 1
}

func constTerm(value uint64, width int) *term {
	return &term{kind: termConst, width: width, value: value & mask(width)}
}

func paramTerm(name string, width int) *term {
	return &term{kind: termParam, width: width, name: name, declared: width}
}

// declaredWidth is a parameter term's declared width: the width it was
// created at, carried through re-widthed copies.
func (t *term) declaredWidth() int {
	if t.declared > 0 {
		return t.declared
	}
	return t.width
}

func binaryTerm(op string, left, right *term) *term {
	if left.kind == termConst && right.kind == termConst {
		m := mask(left.width)
		return constTerm(evalBinary(op, left.value&m, right.value&m, left.width), left.width)
	}
	t := &term{kind: termBinary, width: left.width, op: op, left: left, right: right}
	// Additive identities: x + 0, x - 0, 0 + x are x (at the same width).
	if right.kind == termConst && right.value == 0 && (op == "add" || op == "sub") && left.width == t.width {
		return left
	}
	if left.kind == termConst && left.value == 0 && op == "add" && right.width == t.width {
		return right
	}
	// A mask of every bit at the width is the identity: `x & 0xFFFFFFFF`
	// at 32 bits is x. Without the fold two reads of one address, one of
	// them masked, are different terms, and a coupling offset that is zero
	// (`hr - hx`) looks like a memory difference the diagrams must decide.
	if op == "and" && right.kind == termConst && right.value&mask(left.width) == mask(left.width) && left.width == t.width {
		return left
	}
	if op == "and" && left.kind == termConst && left.value&mask(right.width) == mask(right.width) && right.width == t.width {
		return right
	}
	// x - x and x ^ x are zero; x & x and x | x are x. The two sides are
	// often distinct nodes for one value — two reads of one address, each
	// built afresh — so the comparison is structural, to a small depth.
	if (op == "sub" || op == "xor" || op == "and" || op == "or") && left.width == right.width && left.width == t.width {
		budget := sameTermBudget
		if sameTerm(left, right, &budget) {
			if op == "sub" || op == "xor" {
				return constTerm(0, t.width)
			}
			return left
		}
	}
	return t
}

// sameTermBudget bounds the nodes a structural comparison of two terms
// visits (sameTerm): enough for a read's index arithmetic, not a DAG.
const sameTermBudget = 48

// sameTerm reports two terms structurally equal, visiting at most *budget
// nodes; false when the budget runs out.
func sameTerm(a, b *term, budget *int) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil || *budget <= 0 {
		return false
	}
	*budget--
	if a.kind != b.kind || a.width != b.width || a.op != b.op || a.name != b.name || a.value != b.value || a.declaredWidth() != b.declaredWidth() {
		return false
	}
	switch a.kind {
	case termConst, termParam:
		return true
	}
	if len(a.args) != len(b.args) {
		return false
	}
	for i := range a.args {
		if !sameTerm(a.args[i], b.args[i], budget) {
			return false
		}
	}
	return sameTerm(a.cond, b.cond, budget) && sameTerm(a.left, b.left, budget) && sameTerm(a.right, b.right, budget)
}

// adaptWidth views a term at another width: a narrower term zero-extends,
// a wider one truncates (the machine's and Oak's conversions alike).
func adaptWidth(t *term, width int) *term {
	if t.width < width {
		return zeroExtend(t, width)
	}
	return truncate(t, width)
}

// eval computes the term for a parameter assignment (Oak.AssemblerSemantics
// transliterated: every operation is total and wraps to the width).
// eval computes the term for a parameter assignment (Oak.AssemblerSemantics
// transliterated: every operation is total and wraps to the width). Shared
// subterms are evaluated once per call.
func (t *term) eval(env map[string]uint64) uint64 {
	return mapMemo{}.eval(t, env)
}

// A termMemo remembers the values of shared subterms during one evaluation:
// a map for a single evaluation, the id-indexed termEvaluator for a witness
// pass over many inputs.
type termMemo interface {
	eval(t *term, env map[string]uint64) uint64
}

type mapMemo map[*term]uint64

func (memo mapMemo) eval(t *term, env map[string]uint64) uint64 {
	if cached, seen := memo[t]; seen {
		return cached
	}
	value := t.evalUncached(env, memo)
	memo[t] = value
	return value
}

func (t *term) evalUncached(env map[string]uint64, memo termMemo) uint64 {
	m := mask(t.width)
	switch t.kind {
	case termParam:
		if value, bound := env[t.name]; bound {
			return value & m
		}
		// An element parameter outside the witness environment reads the
		// fixed memory, consistently with symbolic selects.
		if span, k, isElement := elementParam(t.name); isElement {
			return witnessElement(env, span, k, t.declaredWidth()) & m
		}
		return 0
	case termConst:
		return t.value & m
	case termSelect:
		// The element the diagrams' counterexample chose, when it named
		// one (counterexampleOf); else the fixed memory.
		k := memo.eval(t.left, env) & mask(32)
		if value, chosen := env[spanElemName(t.name, int64(k))]; chosen {
			return value & m
		}
		return witnessElement(env, t.name, k, t.width) & m
	case termQuant:
		// The body under every value of the bound parameter, in a memo of
		// its own per value (its subterms depend on the binding); the
		// enumeration stops at the deciding value, as the interpreter's.
		saved, wasBound := env[t.name]
		universal := t.op == "forall"
		holds := universal
		for v := uint64(0); v < uint64(1)<<uint(t.value); v++ {
			env[t.name] = v
			if (mapMemo{}.eval(t.left, env)&1 == 1) != universal {
				holds = !universal
				break
			}
		}
		if wasBound {
			env[t.name] = saved
		} else {
			delete(env, t.name)
		}
		if holds {
			return 1
		}
		return 0
	case termFloat:
		args := make([]uint64, 0, 3)
		widths := make([]int, 0, 3)
		for _, arg := range []*term{t.left, t.right, t.cond} {
			if arg != nil {
				args = append(args, memo.eval(arg, env)&mask(arg.width))
				widths = append(widths, arg.width)
			}
		}
		return floatEval(t.op, t.width, args, widths) & m
	case termApply:
		h := applicationValueStart(t.name, t.width, len(t.args))
		for _, arg := range t.args {
			h = applicationValueWord(h, uint64(arg.width))
			h = applicationValueWord(h, memo.eval(arg, env)&mask(arg.width))
		}
		return h & m
	case termCmp:
		// The comparison happens at the operands' width; t.width is only
		// the width the 1/0 result is used at.
		if conditionHolds(t.op, memo.eval(t.left, env), memo.eval(t.right, env), t.left.width) {
			return 1
		}
		return 0
	case termIte:
		if memo.eval(t.cond, env) != 0 {
			return memo.eval(t.left, env) & m
		}
		return memo.eval(t.right, env) & m
	}
	// Operands evaluate at their own widths (a mask node's inner term keeps
	// its width and modulus); the operation wraps to this term's width.
	l := memo.eval(t.left, env) & m
	r := memo.eval(t.right, env) & m
	return evalBinary(t.op, l, r, t.width)
}

// evalBinary is a binary operation on operand values already masked to
// the width, wrapping to the width (the constructors' constant folds
// call it on the operands' constants without building a node).
func evalBinary(op string, l, r uint64, width int) uint64 {
	m := mask(width)
	switch op {
	case "add":
		return (l + r) & m
	case "sub":
		return (l - r) & m
	case "and":
		return (l & r) & m
	case "or":
		return (l | r) & m
	case "xor":
		return (l ^ r) & m
	case "shl":
		return (l << (r % uint64(width))) & m
	case "shr":
		return (l >> (r % uint64(width))) & m
	case "sar":
		shift := uint(64 - width)
		return uint64(int64(l<<shift)>>shift>>(r%uint64(width))) & m
	case "mul":
		return (l * r) & m
	case "rev", "rev16", "rev32", "rbit", "clz", "cls", "cnt":
		return evalUnary(op, l, width) & m
	}
	if value, ok := evalBinaryExtra(op, l, r, width); ok {
		return value & m
	}
	return 0
}

// String prints a term for diagnostics, bounded: a DAG's expansion can be
// exponential in its depth, so the print stops after a few hundred nodes.
// equalTerms reports two terms structurally identical: the same kind,
// width, name, value, operator, and children — a cheap proof of equality
// before any diagram is built. Memoized over pairs of nodes, since the
// terms are DAGs.
func equalTerms(a, b *term) bool {
	return equalTermsMemo(a, b, map[[2]*term]bool{})
}

func equalTermsMemo(a, b *term, memo map[[2]*term]bool) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	key := [2]*term{a, b}
	if known, seen := memo[key]; seen {
		return known
	}
	memo[key] = false // a cycle (there are none) would read as unequal
	equal := a.kind == b.kind && a.width == b.width && a.name == b.name && a.value == b.value && a.op == b.op && equalTermArgsMemo(a.args, b.args, memo) &&
		equalTermsMemo(a.left, b.left, memo) && equalTermsMemo(a.right, b.right, memo) && equalTermsMemo(a.cond, b.cond, memo)
	memo[key] = equal
	return equal
}

func (t *term) String() string {
	budget := 400
	return t.stringBounded(&budget)
}

func (t *term) stringBounded(budget *int) string {
	*budget--
	if *budget < 0 {
		return "…"
	}
	switch t.kind {
	case termParam:
		return t.name
	case termConst:
		return fmt.Sprintf("%d", t.value)
	case termCmp:
		return fmt.Sprintf("(%s %s %s)", t.left.stringBounded(budget), t.op, t.right.stringBounded(budget))
	case termIte:
		return fmt.Sprintf("(%s ? %s : %s)", t.cond.stringBounded(budget), t.left.stringBounded(budget), t.right.stringBounded(budget))
	case termSelect:
		return fmt.Sprintf("%s[%s]", t.name, t.left.stringBounded(budget))
	case termQuant:
		return fmt.Sprintf("(%s %s:%d. %s)", t.op, t.name, t.value, t.left.stringBounded(budget))
	case termFloat:
		parts := []string{}
		for _, arg := range []*term{t.left, t.right, t.cond} {
			if arg != nil {
				parts = append(parts, arg.stringBounded(budget))
			}
		}
		return fmt.Sprintf("%s%d(%s)", t.op, t.width, strings.Join(parts, ", "))
	case termApply:
		parts := make([]string, len(t.args))
		for i, arg := range t.args {
			parts[i] = arg.stringBounded(budget)
		}
		return fmt.Sprintf("%s:%d(%s)", t.name, t.width, strings.Join(parts, ", "))
	}
	return fmt.Sprintf("(%s %s %s)", t.left.stringBounded(budget), t.op, t.right.stringBounded(budget))
}

// --- linear normal form ------------------------------------------------

// linearForm is Σ coeff·param + constant modulo 2^width; nil when the term
// is not linear (and, or, xor, shr, or a non-constant shift).
type linearForm struct {
	width    int
	coeffs   map[string]uint64
	constant uint64
	// atoms is the term behind each name in coeffs — the parameter or the
	// memory read — so a form can be spelled back as one canonical term
	// (canonicalLinear).
	atoms map[string]*term
}

// linearAt computes the form modulo 2^w. A mask by at least w bits is
// transparent modulo 2^w, which is how the wN write/read discipline's
// masks disappear from a 32-bit result; a narrower mask is not linear.
func (t *term) linearAt(w int) *linearForm {
	return t.linearAtMemo(w, map[*term]*linearForm{}, map[*term]bool{})
}

// linearAtMemo shares the normalization of shared subterms (terms are
// DAGs); seen records subterms already normalized, nil results included.
func (t *term) linearAtMemo(w int, memo map[*term]*linearForm, seen map[*term]bool) *linearForm {
	if seen[t] {
		return memo[t]
	}
	form := t.linearAtUncached(w, memo, seen)
	seen[t] = true
	memo[t] = form
	return form
}

func (t *term) linearAtUncached(w int, memo map[*term]*linearForm, seen map[*term]bool) *linearForm {
	m := mask(w)
	switch t.kind {
	case termParam:
		return &linearForm{width: w, coeffs: map[string]uint64{t.name: 1}, atoms: map[string]*term{t.name: t}}
	case termConst:
		return &linearForm{width: w, constant: t.value & m}
	case termSelect:
		// A memory read at a symbolic index is an atom of the form — the
		// same read on both sides (one memory, one index term) is one
		// unknown, so `s[dom].pool_base + u64(s[dom].root) * page_size`
		// (the OS pilot's get_root_pa) decides linearly, where the
		// 64-bit sum at the bit level exceeded the budget. Only a read
		// whose element fits the form's width (a narrower one is
		// zero-extended by the convention over parameters).
		if t.width > w {
			return nil
		}
		atom := t.selectAtom()
		return &linearForm{width: w, coeffs: map[string]uint64{atom: 1}, atoms: map[string]*term{atom: t}}
	case termCmp, termIte, termFloat, termApply, termQuant:
		return nil
	}
	switch t.op {
	case "and":
		if t.right.kind == termConst && t.right.value&m == m {
			return t.left.linearAtMemo(w, memo, seen)
		}
		if t.left.kind == termConst && t.left.value&m == m {
			return t.right.linearAtMemo(w, memo, seen)
		}
		// A mask of low ones that covers every bit the operand can have
		// set is the identity: `u64(index)` over a u16 parameter is
		// `index and 0xFFFF` on the Oak side and `and w1, w1, #65535` read
		// as x1 on the machine's — both the parameter itself, so
		// `pool_base + index * 4096` and `pool_base + (index << 12)`
		// decide in the linear normal form rather than at the bit level,
		// where the 64-bit sum of two unknowns exceeds the budget.
		for _, sides := range [2][2]*term{{t.right, t.left}, {t.left, t.right}} {
			maskTerm, operand := sides[0], sides[1]
			if maskTerm.kind != termConst {
				continue
			}
			k := lowOnes(maskTerm.value & m)
			if k < 0 {
				continue
			}
			// The operand's bits at or above the mask are gone: the
			// machine's read of a u16 argument register is
			// `(index#hi shl 16) or index`, the unspecified upper bits
			// beside the value, and `and 65535` leaves the value.
			if kept := stripAbove(operand, k); kept != nil && kept.knownBits() <= k {
				return kept.linearAtMemo(w, memo, seen)
			}
		}
		return nil
	case "add", "sub":
		l, r := t.left.linearAtMemo(w, memo, seen), t.right.linearAtMemo(w, memo, seen)
		if l == nil || r == nil {
			return nil
		}
		out := &linearForm{width: w, coeffs: map[string]uint64{}, atoms: mergeAtoms(l, r)}
		for name, c := range l.coeffs {
			out.coeffs[name] = c
		}
		for name, c := range r.coeffs {
			if t.op == "add" {
				out.coeffs[name] = (out.coeffs[name] + c) & m
			} else {
				out.coeffs[name] = (out.coeffs[name] - c) & m
			}
		}
		if t.op == "add" {
			out.constant = (l.constant + r.constant) & m
		} else {
			out.constant = (l.constant - r.constant) & m
		}
		return out.trim()
	case "mul":
		// Scaling by a constant keeps the form linear.
		if t.width < w {
			return nil
		}
		variable, factor := t.left, t.right
		if variable.kind == termConst {
			variable, factor = t.right, t.left
		}
		if factor.kind != termConst {
			return nil
		}
		l := variable.linearAtMemo(w, memo, seen)
		if l == nil {
			return nil
		}
		out := &linearForm{width: w, coeffs: map[string]uint64{}, constant: (l.constant * factor.value) & m, atoms: l.atoms}
		for name, c := range l.coeffs {
			out.coeffs[name] = (c * factor.value) & m
		}
		return out.trim()
	case "shl":
		if t.right.kind != termConst || t.width < w {
			return nil
		}
		l := t.left.linearAtMemo(w, memo, seen)
		if l == nil {
			return nil
		}
		factor := uint64(1) << (t.right.value % uint64(t.width))
		out := &linearForm{width: w, coeffs: map[string]uint64{}, constant: (l.constant * factor) & m, atoms: l.atoms}
		for name, c := range l.coeffs {
			out.coeffs[name] = (c * factor) & m
		}
		return out.trim()
	}
	return nil
}

// lowOnes is the count of a mask's low ones when the mask is exactly that
// (2^k - 1), else -1.
func lowOnes(mask uint64) int {
	if mask&(mask+1) != 0 {
		return -1
	}
	return bits.Len64(mask)
}

// stripAbove is the term equal to t under a mask of k low ones, when the
// bits at or above k are separable: a term whose known bits fit is
// itself, a constant is masked, a shift by at least k is zero, and an or
// or xor strips each side (a side that vanishes leaves the other). Nil
// when the bits cannot be separated.
func stripAbove(t *term, k int) *term {
	if k <= 0 || k > t.width {
		return nil
	}
	if t.knownBits() <= k {
		return t
	}
	switch {
	case t.kind == termConst:
		return constTerm(t.value&(uint64(1)<<uint(k)-1), t.width)
	case t.kind == termBinary && t.op == "shl" && t.right.kind == termConst && t.right.value >= uint64(k) && t.right.value < uint64(t.width):
		return constTerm(0, t.width)
	case t.kind == termBinary && (t.op == "or" || t.op == "xor"):
		left, right := stripAbove(t.left, k), stripAbove(t.right, k)
		if left == nil || right == nil {
			return nil
		}
		if left.kind == termConst && left.value == 0 {
			return right
		}
		if right.kind == termConst && right.value == 0 {
			return left
		}
		return binaryTerm(t.op, left, right)
	case t.kind == termBinary && t.op == "and":
		left, right := stripAbove(t.left, k), stripAbove(t.right, k)
		if left == nil || right == nil {
			return nil
		}
		return binaryTerm("and", left, right)
	}
	return nil
}

// knownBits is the number of low bits a term can have set: a parameter's
// declared width (a u16 parameter read at 64 bits is zero-extended, the
// convention of zeroExtend and truncate over parameters), a constant's
// length, a mask's low ones, else the term's width.
func (t *term) knownBits() int {
	switch t.kind {
	case termParam:
		if t.declared > 0 && t.declared < t.width {
			return t.declared
		}
		return t.width
	case termConst:
		return bits.Len64(t.value & mask(t.width))
	case termBinary:
		if t.op == "and" {
			known := t.width
			for _, side := range [2]*term{t.left, t.right} {
				if side.kind == termConst {
					if ones := lowOnes(side.value & mask(t.width)); ones >= 0 && ones < known {
						known = ones
					}
				} else if k := side.knownBits(); k < known {
					known = k
				}
			}
			return known
		}
		if t.op == "shr" && t.right.kind == termConst && t.right.value < uint64(t.width) {
			return t.width - int(t.right.value)
		}
	}
	return t.width
}

// selectAtom names a memory read as an atom of the linear normal form:
// the memory and its index in the index's own linear normal form when it
// has one, so two reads whose index terms differ in spelling but agree
// modulo the index width — the machine's `49152 * (dom and 0xFFFFFFFF) +
// (((t#hi shl 16) or t) and 65535) shl 11 + i` and the Oak side's
// `49152 * dom + (t and 65535) shl 11 + i` for `s[dom].pages[cell(t, i)]`
// (the OS pilot's get_page_entry) — are one unknown. Indices are
// compared at their own width, which is the width the element is chosen
// at, so equal forms read the same element. An index without a form
// keeps its spelling.
func (t *term) selectAtom() string {
	if t.left != nil && t.left.width > 0 {
		if index := t.left.linearAt(t.left.width); index != nil {
			return t.name + "[" + index.compact() + "]"
		}
	}
	return t.String()
}

// mergeAtoms joins the atoms of two forms (the same name is the same term
// up to spelling; either spelling serves, canonicalLinear respells it).
func mergeAtoms(l, r *linearForm) map[string]*term {
	out := make(map[string]*term, len(l.atoms)+len(r.atoms))
	for name, t := range l.atoms {
		out[name] = t
	}
	for name, t := range r.atoms {
		if _, seen := out[name]; !seen {
			out[name] = t
		}
	}
	return out
}

func (f *linearForm) trim() *linearForm {
	for name, c := range f.coeffs {
		if c == 0 {
			delete(f.coeffs, name)
		}
	}
	return f
}

func (f *linearForm) String() string {
	names := make([]string, 0, len(f.coeffs))
	for name := range f.coeffs {
		names = append(names, name)
	}
	sort.Strings(names)
	parts := make([]string, 0, len(names)+1)
	for _, name := range names {
		parts = append(parts, fmt.Sprintf("%d*%s", f.coeffs[name], name))
	}
	parts = append(parts, strconv.FormatUint(f.constant, 10))
	return strings.Join(parts, " + ") + fmt.Sprintf(" (mod 2^%d)", f.width)
}

// compact spells the form without the unit coefficients, the zero
// constant, and the modulus: `dom` for a parameter index, `49152*dom + i
// + 2048*t` for a scaled one. It names select atoms, where the width is
// the index's own.
func (f *linearForm) compact() string {
	names := make([]string, 0, len(f.coeffs))
	for name := range f.coeffs {
		names = append(names, name)
	}
	sort.Strings(names)
	parts := make([]string, 0, len(names)+1)
	for _, name := range names {
		if f.coeffs[name] == 1 {
			parts = append(parts, name)
		} else {
			parts = append(parts, fmt.Sprintf("%d*%s", f.coeffs[name], name))
		}
	}
	if f.constant != 0 || len(parts) == 0 {
		parts = append(parts, strconv.FormatUint(f.constant, 10))
	}
	return strings.Join(parts, " + ")
}

func (f *linearForm) equal(g *linearForm) bool {
	if f.width != g.width || f.constant != g.constant || len(f.coeffs) != len(g.coeffs) {
		return false
	}
	for name, c := range f.coeffs {
		if g.coeffs[name] != c {
			return false
		}
	}
	return true
}

// --- symbolic execution of the asm body ------------------------------------

type symbolicState struct {
	arch  string        // the lane: ArchArm64 or ArchRV64 (callee-saved numbering)
	regs  map[int]*term // physical register -> 64-bit term
	flags *flagsFact    // NZCV as the operands that produced them; nil until set
	// invalidEntryGPR records entry-readable physical registers whose
	// incoming values were destroyed by a call. Merely deleting regs is
	// insufficient: lazy reads would recreate entry.xN after that call.
	// This fact is monotonic on one path and joins by set union.
	invalidEntryGPR map[int]bool
	// The frame: sp's displacement below its entry value (the seam checker
	// tracks the same number exactly) and the slots written so far, keyed
	// by entry-relative address. A load reads back exactly the term a store
	// of the same width put there; anything else is outside the subset.
	disp  int64
	frame map[int64]frameSlot
	// vregs is the vector file: register number -> 128-bit value as lanes
	// (asm/verify_vector.go); nil until a vector instruction runs.
	vregs map[int]vecValue
	// unknownFrom, when set, is the lowest frame address a store at a
	// data-dependent index reached: slots from there up hold opaque values.
	unknownFrom *int64
	// bounds: register number -> exclusive bound K established on this
	// path by a trap guard or an unsigned conditional against a constant,
	// cleared when the register is written. A frame store at the
	// register's index then names K possible slots (registerFrameAccess).
	bounds map[int]uint64
	// fregs is the RV64 lane's floating-point file (f0–f31, a class of its
	// own): register number -> the IEEE bit pattern at its width
	// (asm/rv64_verify_float.go); nil until a float instruction runs.
	fregs map[int]*term
	// rvcfg is the RV64 lane's fixed vector configuration (K lanes of S
	// bits, asm/rv64_verify_vector.go); nil until a vsetivli sets one.
	rvcfg *rvVectorConfigVerify
	// globals: the package-global cells this path has written, by Oak
	// name, at the cell's width (docs/spec/94-assembler.md §9); a cell not
	// here still holds its entry value, the parameter `global:NAME`.
	globals map[string]*term
	// writes: the stores this path made through span parameters, by
	// parameter, oldest first (asm/effects.go); a read consults them
	// before the entry memory, and the final logs are compared with the
	// Oak body's.
	writes map[string][]*spanWrite
	// notes is the execution's shared record (pathNotes); nil in a state
	// that reports nothing (a callee's summary, a witness run).
	notes *pathNotes
	// path is the chain of branches this path took at every undecided
	// fork, nil before the first (pathNode). A loop or a call with loops
	// reached again on another path merges its event's fields under the
	// path's condition (loopSite, mergeLoopEvents).
	path *pathNode
	// termBounds: the RV64 lane's index guards by the index's term —
	// `li rK, K; bgeu rI, rK, trap` bounds the value rI held below K —
	// which survives the scaling and the add that rewrite the register
	// (`slli rI, rI, s; add rI, rB, rI`, asm/rv64_frame_index.go).
	termBounds map[*term]uint64
	// trapped is the condition under which a trap guard passed so far on
	// this path was taken (nil: none passed), and sysEvents the system
	// effects the path has performed, oldest first (asm/system_effects.go).
	trapped   *term
	sysEvents []*sysEvent
	// orderLog: the path's accesses of span cells, in order, each with the
	// strength of its instruction (asm/ordering.go).
	orderLog []orderAccess
}

type frameSlot struct {
	value *term
	width int // bytes
	// vec, on the low half of a whole q-register store, is the vector
	// value stored, and hi the term written to the high half: a whole
	// reload gives the value back lane for lane while both halves stand
	// (vectorFrameAccessAt), so a vector kept in a caller-saved home and
	// saved around a call keeps its lane structure for the proof.
	vec *vecValue
	hi  *term
}

// pathNotes is what every path of one execution reports back to the
// verdict, shared by the states of a fork (clone copies the pointer):
// shiftGuardMax is the largest trap bound under which a register-count
// shift ran — math.MaxUint64 for a count no guard bounded — so the Oak
// lowering admits a variable shift count only when the machine trapped
// at or below Oak's width on every such shift (docs/spec/94-assembler.md
// §8, variable shift counts; lowerVariableShift).
type pathNotes struct {
	shiftGuardMax uint64
}

// noteVariableShift records a shift whose count came from register num,
// guarded on this path by the trap bound bounds[num] if any.
func (s *symbolicState) noteVariableShift(num int) {
	if s.notes == nil {
		return
	}
	bound, guarded := s.bounds[num]
	if !guarded {
		bound = math.MaxUint64
	}
	if bound > s.notes.shiftGuardMax {
		s.notes.shiftGuardMax = bound
	}
}

// flagsFact records what produced the flags: cmp/subs leave NZCV as the
// flags of `left - right` at width, which every condition code reads as a
// comparison of the two operands. adds sets flags the comparison reading
// does not describe (unknown).
type flagsFact struct {
	left, right *term
	width       int
	kind        string // "" (cmp/subs: left - right), "add" (adds: left + right), "and" (tst: left & right)
	unknown     bool
	// float: fcmp left, right — the codes read as IEEE predicates
	// (asm/verify_float.go floatCondition).
	float bool
	// ccmp: the comparison's flags when cond holds, else the immediate NZCV.
	cond     *term
	elseNZCV int64
	// A `cmp wI, #K`: the register and the immediate, for the index bound a
	// `b.hs <trap>` on these flags establishes on the fall-through path
	// (symbolicState.bounds); indexReg is -1 otherwise.
	indexReg int
	bound    uint64
}

func (s *symbolicState) read(reg Register) (*term, bool) {
	if reg.ZeroRegister() {
		return constTerm(0, widthOf(reg.Class)), true
	}
	if reg.Class == ClassRV64F {
		value, bound := s.fregs[reg.Num]
		if !bound && rv64FloatCalleeSaved(reg.Num) {
			// A callee-saved float register (fs0–fs11) carries the caller's
			// pattern on entry: an opaque symbol the save/restore pair
			// round-trips (LP64D, docs/spec/94-assembler.md §9).
			value = paramTerm(fmt.Sprintf("entry.f%d", reg.Num), 64)
			if s.fregs == nil {
				s.fregs = map[int]*term{}
			}
			s.fregs[reg.Num] = value
			bound = true
		}
		return value, bound
	}
	value, ok := s.regs[reg.Num]
	if !ok && !s.invalidEntryGPR[reg.Num] && verifierEntryReadableGPR(s.arch, reg.Num) {
		// A callee-saved register carries the caller's value on entry: an
		// opaque symbol, which a save/restore pair round-trips unchanged.
		value = paramTerm(fmt.Sprintf("entry.x%d", reg.Num), 64)
		s.regs[reg.Num] = value
		ok = true
	}
	if !ok {
		return nil, false
	}
	if reg.Class == ClassW {
		// A w view reads back the 32-bit term a w write zero-extended (not
		// a mask over the extension): the machine then spells an element
		// index exactly as the Oak side does, and the two sides' reads of
		// one element share a single abstraction in the decision.
		if value.kind == termBinary && value.op == "and" && value.right.kind == termConst && value.right.value == mask(32) && value.left.width == 32 {
			return value.left, true
		}
		return truncate(value, 32), true
	}
	return value, true
}

// clobberGPR discards the register's current value and any path-bound fact.
// If the ABI allowed this register's entry value to be read lazily, that
// authority is now permanently invalid on this execution path. A later
// actual write can bind a new value; it never reinstates the entry value.
func (s *symbolicState) clobberGPR(num int) {
	delete(s.regs, num)
	delete(s.bounds, num)
	if verifierEntryReadableGPR(s.arch, num) {
		if s.invalidEntryGPR == nil {
			s.invalidEntryGPR = make(map[int]bool)
		}
		s.invalidEntryGPR[num] = true
	}
}

func (s *symbolicState) write(reg Register, value *term) {
	if reg.ZeroRegister() {
		return
	}
	if reg.Class == ClassRV64F {
		if s.fregs == nil {
			s.fregs = map[int]*term{}
		}
		s.fregs[reg.Num] = value
		return
	}
	if reg.Class == ClassW {
		value = zeroExtend(value, 64) // AArch64: a 32-bit write zeroes the upper half
	}
	s.regs[reg.Num] = value
	delete(s.bounds, reg.Num)
}

// The proof's names for a global (docs/spec/94-assembler.md §9): its
// value on entry (`global:NAME`, a parameter at the scalar's width), its
// address, and its page address (64-bit parameters the loads recognize).
const globalParamPrefix = "global:"

func globalParam(name string) string    { return globalParamPrefix + name }
func globalAddrName(name string) string { return "&" + globalParamPrefix + name }
func globalPageName(name string) string { return "&" + globalParamPrefix + name + "#page" }

// globalAddrOf recognizes a global's address term.
func globalAddrOf(t *term) (string, bool) {
	if t == nil || t.kind != termParam || !strings.HasPrefix(t.name, "&"+globalParamPrefix) || strings.HasSuffix(t.name, "#page") {
		return "", false
	}
	return t.name[len("&"+globalParamPrefix):], true
}

func widthOf(class RegClass) int {
	if class == ClassW {
		return 32
	}
	return 64
}

// truncate/zeroExtend realize the width views of Oak.AssemblerSemantics
// explicitly: a value never changes meaning, only the mask applied to it.
// Parameters and constants are the same number at either width (parameter
// values are bounded by their declared width); a computed term is wrapped
// in an explicit and-mask, so the inner operation keeps its own width and
// modulus and eval never reinterprets it.
func truncate(t *term, width int) *term {
	if t.width == width {
		return t
	}
	switch t.kind {
	case termConst:
		return constTerm(t.value, width)
	case termParam:
		return &term{kind: termParam, width: width, name: t.name, declared: t.declaredWidth()}
	case termCmp:
		return &term{kind: termCmp, width: width, op: t.op, left: t.left, right: t.right}
	case termBinary:
		// Truncating a zero-extension back to its width is the extended term.
		if t.op == "and" && t.right.kind == termConst && t.right.value == mask(width) && t.left.width == width {
			return t.left
		}
		// A mask that keeps every bit under the width is invisible under
		// it: `(x and 0xFFFFFFFF) at 32 bits` is x at 32 bits (the
		// machine's `mov w, w` of a result then read at its width). Not
		// over a parameter: a parameter at a width is the parameter, and
		// its extension back (the case above, the Oak lowering's
		// convention with its own masks) would forget the mask.
		if t.op == "and" && t.right.kind == termConst && t.right.value&mask(width) == mask(width) && t.left.width > width && t.left.kind != termParam {
			return truncate(t.left, width)
		}
		// Bits placed above the width vanish under it: a call's result with
		// its unspecified upper bits (`(r and mask) or (hi shl 32)`) read
		// at its width is the result — the same term the Oak side builds,
		// where the wrapper kept a select at a symbolic index from being
		// one term on both sides.
		if t.op == "or" {
			if shiftedAbove(t.right, width) {
				return truncate(t.left, width)
			}
			if shiftedAbove(t.left, width) {
				return truncate(t.right, width)
			}
		}
	}
	return &term{kind: termBinary, width: width, op: "and", left: t, right: constTerm(mask(width), width)}
}

// shiftedAbove reports a term whose every set bit lies at or above the
// width: a left shift, at a width the count stays below (a count at the
// term's width wraps to zero in this algebra, as the machine's does), by
// a constant of at least the width truncated to.
func shiftedAbove(t *term, width int) bool {
	return t.kind == termBinary && t.op == "shl" && t.right.kind == termConst && t.right.value < uint64(t.width) && t.right.value >= uint64(width)
}

func zeroExtend(t *term, width int) *term {
	if t.width == width {
		return t
	}
	switch t.kind {
	case termConst:
		return constTerm(t.value&mask(t.width), width)
	case termParam:
		// A view narrower than the declared input has already discarded
		// bits. Widening the parameter node itself would recover those bits
		// from the input environment, so preserve the truncation as a mask.
		if t.declaredWidth() <= t.width {
			return &term{kind: termParam, width: width, name: t.name, declared: t.declaredWidth()}
		}
	case termCmp:
		return &term{kind: termCmp, width: width, op: t.op, left: t.left, right: t.right}
	case termBinary:
		// Extending a truncation of a wider term is the wider term masked.
		if t.op == "and" && t.right.kind == termConst && t.right.value == mask(t.width) && t.left.width == width {
			return &term{kind: termBinary, width: width, op: "and", left: t.left, right: constTerm(mask(t.width), width)}
		}
	}
	// The narrow computation's wrap is preserved by masking to its width.
	return &term{kind: termBinary, width: width, op: "and", left: t, right: constTerm(mask(t.width), width)}
}

var verifiableOps = map[string]string{"add": "add", "sub": "sub", "adds": "add", "subs": "sub", "and": "and", "orr": "or", "eor": "xor", "lsl": "shl", "lsr": "shr", "asr": "sar", "mul": "mul"}

// executeBody symbolically executes the body along every path; reports (result
// term, "", true) or ("", reason, false) when the body is outside the
// verified subset.
func executeBody(fn *Function, sig *ast.FunctionStatement, concrete map[string]uint64) (*term, *pathExecutor, string, bool) {
	return executeBodyChunk(fn, sig, concrete, 0, 0)
}

// executeBodyHalf is executeBody delivering, for a vector result, the
// given 64-bit half of v0 (asm/verify_vector.go verifyVectorResult).
func executeBodyHalf(fn *Function, sig *ast.FunctionStatement, concrete map[string]uint64, half int) (*term, *pathExecutor, string, bool) {
	return executeBodyChunk(fn, sig, concrete, half, 0)
}

// executeBodyChunk is executeBody delivering, for a record result of two
// register chunks (9 to 16 bytes: x0 and x1, a0 and a1), the given chunk.
func executeBodyChunk(fn *Function, sig *ast.FunctionStatement, concrete map[string]uint64, half, chunk int) (*term, *pathExecutor, string, bool) {
	return executeBodyChunkWithMode(fn, sig, concrete, half, chunk, false)
}

func executeBodyChunkWithMode(fn *Function, sig *ast.FunctionStatement, concrete map[string]uint64, half, chunk int, abstractAllPure bool) (*term, *pathExecutor, string, bool) {
	// Every path to its end first: the result is then a select tree on the
	// branch conditions, which the decision splits well. Past the path
	// budget the body runs again merging its paths at their joins
	// (joinPoints), linear in the forks rather than exponential.
	result, exec, reason, ok := executeBodyChunkJoiningWithMode(fn, sig, concrete, half, chunk, false, abstractAllPure)
	if !ok && (strings.HasPrefix(reason, "more paths than the verifier's budget") || (exec != nil && exec.incompatibleLoopPaths)) {
		// A fork can make a later loop constant on one arm and symbolic
		// on the other. Joining the incoming values lets the shared site
		// run once with its full input. All proof obligations are rebuilt.
		return executeBodyChunkJoiningWithMode(fn, sig, concrete, half, chunk, true, abstractAllPure)
	}
	if ok && exec != nil && !exec.loopsInLayoutOrder() {
		if os.Getenv("OAK_VERIFY_TRACE") != "" {
			fmt.Fprintf(os.Stderr, "verify %s: loop events out of layout order; running again merging at the joins\n", fn.Name)
		}
		// A fork's first side ran past the meeting point and summarized
		// the loops there before the other side's (`groups == 1 ? {loop}
		// | {loop}` then a loop): the events are numbered out of the Oak
		// body's order. Merging at the joins numbers them as the Oak side
		// does; when that run fails, the first stands.
		if joined, joinedExec, joinedReason, joinedOK := executeBodyChunkJoiningWithMode(fn, sig, concrete, half, chunk, true, abstractAllPure); joinedOK {
			return joined, joinedExec, joinedReason, joinedOK
		}
	}
	return result, exec, reason, ok
}

func executeBodyChunkJoining(fn *Function, sig *ast.FunctionStatement, concrete map[string]uint64, half, chunk int, joins bool) (*term, *pathExecutor, string, bool) {
	return executeBodyChunkJoiningWithMode(fn, sig, concrete, half, chunk, joins, false)
}

func executeBodyChunkJoiningWithMode(fn *Function, sig *ast.FunctionStatement, concrete map[string]uint64, half, chunk int, joins, abstractAllPure bool) (*term, *pathExecutor, string, bool) {
	state := &symbolicState{arch: fn.Arch, regs: map[int]*term{}, notes: &pathNotes{}}
	params := map[string]RegClass{}
	var resultArea []compositeLeaf // a record result returned through memory: its leaves
	spans := map[string]int64{}    // span/view parameter -> element size in bytes
	declared := map[string]int{}
	composites := map[string]compositeArg{}
	recordSpans := map[string]recordSpanArg{}
	boolParams := map[string]bool{}
	vectors := map[string]typechecker.SimdShape{} // vector parameter -> shape
	// input is a parameter's entry term: symbolic, or the witness value in
	// a concrete run (which is what lets a data-dependent loop unroll).
	input := func(name string, width int) *term {
		if value, isConcrete := concrete[name]; isConcrete {
			return constTerm(value, width)
		}
		return paramTerm(name, width)
	}
	if fn.Arch == ArchRV64 {
		// The RV64 lane binds under the LP64 psABI (asm/rv64_verify.go).
		if reason, ok := bindRV64Params(fn, sig, state, input, spans, declared, composites); !ok {
			return nil, nil, reason, false
		}
	}
	for _, param := range sig.Parameters {
		if fn.Arch == ArchRV64 {
			break
		}
		if comp, isComposite := fn.Composites[typeText(param.Type)]; isComposite && len(comp.Fields) > 0 {
			// A record or tagged union: its scalar leaves are the parameters
			// (p.f, p.a.x, p.buf[2], p.tag, p.Circle); it arrives as x-register
			// chunks assembled from them, or by reference to a copy.
			leaves, reason, ok := compositeLeaves(fn.Composites, typeText(param.Type), param.Name.Value, 0, nil)
			if !ok {
				return nil, nil, reason, false
			}
			for _, leaf := range leaves {
				declared[leaf.name] = leaf.width
			}
			composites[param.Name.Value] = compositeArg{leaves: leaves, size: comp.Size}
			continue
		}
		if elem, _, isSpan := spanShape(param.Type); isSpan {
			spans[param.Name.Value] = elem
			declared[spanLenName(param.Name.Value)] = 32
			declared[spanBaseName(param.Name.Value)] = 64
			continue
		}
		if arg, reason, isRecordSpan, ok := recordSpanOf(fn.Composites, param.Type); isRecordSpan {
			// A span of records: its element size is the record's, and a
			// field read through an element address is a leaf's select term.
			if !ok {
				return nil, nil, reason, false
			}
			spans[param.Name.Value] = arg.size
			recordSpans[param.Name.Value] = arg
			declared[spanLenName(param.Name.Value)] = 32
			declared[spanBaseName(param.Name.Value)] = 64
			continue
		}
		class, ok := contractClass(param.Type)
		if shape, isVector := vectorShape(param.Type); isVector && ok && class == ClassV {
			// A fixed vector: its lanes are the leaves `p[k]`, the register
			// the whole (asm/verify_vector.go).
			vectors[param.Name.Value] = shape
			for k := 0; k < shape.Lanes; k++ {
				declared[spanElemName(param.Name.Value, int64(k))] = laneWidth(shape)
			}
			continue
		}
		if !ok {
			return nil, nil, "vector or non-integer parameters", false
		}
		if class == ClassV {
			// A float: its IEEE bit pattern in the low lane of its vector
			// register (asm/verify_float.go).
			bits, _, isFloat := contractBits(param.Type)
			if !isFloat {
				return nil, nil, "vector or non-integer parameters", false
			}
			params[param.Name.Value] = class
			declared[param.Name.Value] = bits
			continue
		}
		params[param.Name.Value] = class
		bits, _, _ := contractBits(param.Type)
		declared[param.Name.Value] = bits
		if typeText(param.Type) == "Bool" {
			// A Bool crosses the boundary as the C enum: an int holding 0 or
			// 1, every bit of the low word defined.
			boolParams[param.Name.Value] = true
		} else if bits < 32 {
			// AAPCS64 leaves the register bits above a narrow argument
			// unspecified: they are a fresh unknown the body must not depend on.
			declared[upperBitsName(param.Name.Value)] = 32 - bits
		}
	}
	entryWord := func(name string, low *term) *term {
		return arm64EntryWord(name, low, declared, input)
	}
	for _, binding := range fn.Bindings {
		if fn.Arch == ArchRV64 {
			break
		}
		if binding.OnStack {
			// A parameter in the caller's outgoing area: the frame slot at
			// Stack bytes above the entry sp holds it, at the size the
			// caller stored it (classifyArguments: a narrow scalar its own
			// bytes, a Bool the four of the C int, a 64-bit scalar eight),
			// a span's base at Stack and its 32-bit length at Stack+8, a
			// by-value record its chunks, a by-reference one its address
			// (docs/spec/94-assembler.md §8, thirty-second increment;
			// Oak.StackArguments). The body's loads then read the
			// parameters as they read any frame slot.
			if state.frame == nil {
				state.frame = map[int64]frameSlot{}
			}
			switch {
			case composites[binding.Param].leaves != nil:
				cp := composites[binding.Param]
				if cp.size > 16 {
					state.storeSlot(binding.Stack, paramTerm(spanBaseName(binding.Param), 64), 8)
					continue
				}
				state.storeSlot(binding.Stack, chunkTerm(cp.leaves, 0, input), 8)
				if cp.size > 8 {
					state.storeSlot(binding.Stack+8, chunkTerm(cp.leaves, 1, input), 8)
				}
			case spans[binding.Param] != 0:
				state.storeSlot(binding.Stack, paramTerm(spanBaseName(binding.Param), 64), 8)
				state.storeSlot(binding.Stack+8, input(spanLenName(binding.Param), 32), 4)
			case vectors[binding.Param].Lanes != 0:
				// A vector past v0–v7: its sixteen bytes in the outgoing
				// area, the lanes packed as the register would hold them,
				// two eight-byte slots the body's `ldr q` reads whole.
				halves := vectorParamValue(binding.Param, vectors[binding.Param], input).halves()
				state.storeSlot(binding.Stack, halves[0], 8)
				state.storeSlot(binding.Stack+8, halves[1], 8)
			case params[binding.Param] == ClassV:
				// A float past v0–v7: its bit pattern at its own size.
				bits := declared[binding.Param]
				state.storeSlot(binding.Stack, input(binding.Param, bits), int64(bits)/8)
			case params[binding.Param] == ClassX:
				state.storeSlot(binding.Stack, input(binding.Param, 64), 8)
			case boolParams[binding.Param]:
				state.storeSlot(binding.Stack, zeroExtend(input(binding.Param, 1), 32), 4)
			default:
				bits := declared[binding.Param]
				if bits < 32 {
					state.storeSlot(binding.Stack, input(binding.Param, bits), int64(bits+7)/8)
				} else {
					state.storeSlot(binding.Stack, input(binding.Param, 32), 4)
				}
			}
			continue
		}
		if cp, isComposite := composites[binding.Param]; isComposite {
			if cp.size > 16 {
				// By reference: loads through the base at a leaf's exact
				// offset and width read that leaf.
				state.regs[binding.Register.Num] = paramTerm(spanBaseName(binding.Param), 64)
				continue
			}
			state.regs[binding.Register.Num] = chunkTerm(cp.leaves, 0, input)
			if binding.Length != nil {
				state.regs[binding.Length.Num] = chunkTerm(cp.leaves, 1, input)
			}
			continue
		}
		if binding.Length != nil {
			// A span arrives as its {base, len} pair: the base is the opaque
			// address term `&v` (memory through it resolves to element
			// parameters), the length the 32-bit parameter len(v).
			if _, isSpan := spans[binding.Param]; !isSpan {
				return nil, nil, "span binding of a non-span parameter", false
			}
			state.regs[binding.Register.Num] = paramTerm(spanBaseName(binding.Param), 64)
			length := spanLenName(binding.Param)
			state.regs[binding.Length.Num] = entryWord(length, input(length, 32))
			continue
		}
		if shape, isVector := vectors[binding.Param]; isVector {
			if binding.Register.Class != ClassV {
				return nil, nil, "a vector parameter bound outside the vector file", false
			}
			state.writeVec(binding.Register.Num, vectorParamValue(binding.Param, shape, input))
			continue
		}
		class := params[binding.Param]
		bits := declared[binding.Param]
		switch {
		case class == ClassV:
			if binding.Register.Class != ClassV {
				return nil, nil, "a float parameter bound outside the vector file", false
			}
			state.writeVec(binding.Register.Num, vecFromLow(zeroExtend(input(binding.Param, bits), 64)))
		case class == ClassX:
			state.regs[binding.Register.Num] = input(binding.Param, 64)
		case boolParams[binding.Param]:
			state.regs[binding.Register.Num] = entryWord(binding.Param, input(binding.Param, 1))
		case bits < 32:
			// The narrow value in the low bits, unspecified bits above it.
			low := zeroExtend(input(binding.Param, bits), 32)
			high := binaryTerm("shl", zeroExtend(input(upperBitsName(binding.Param), 32-bits), 32), constTerm(uint64(bits), 32))
			state.regs[binding.Register.Num] = entryWord(binding.Param, binaryTerm("or", high, low))
		default:
			state.regs[binding.Register.Num] = entryWord(binding.Param, input(binding.Param, 32))
		}
	}
	// The program's constant tables read as spans named by their Oak
	// identifiers: `adrl`/`la` binds a register to the base `&T`, and a
	// load through it is the element term T[k] — the same term the Oak
	// side gives T[k] (docs/spec/94-assembler.md §9, constant tables).
	for symbol, table := range fn.Tables {
		if table.Elem > 0 {
			spans[TableName(symbol)] = table.Elem
		}
	}
	// The program's writable top-level arrays likewise (declareGlobalArrays
	// on the Oak side): the array's address binds to the span base `&NAME`
	// (bindGlobalAddress), and the checker bounds its elements as it
	// bounds a frame array's.
	for name, global := range fn.Globals {
		if elem, _, _, isArray := globalArrayShape(global); isArray {
			if _, shadowed := spans[name]; !shadowed {
				spans[name] = elem
			}
		}
	}
	// The body's large owned arrays (Function.FrameObjects with a name):
	// spans named by the local, zero at entry (frameSpanAccess).
	var frameSpans []frameSpan
	zeroSpans, localSpans := map[string]bool{}, map[string]bool{}
	for _, obj := range fn.FrameObjects {
		if obj.Name == "" || obj.Elem <= 0 {
			continue
		}
		if local := frameSpanLocal(obj.Name); local != "" {
			// A record local's large array field (bindRecord): a span
			// when the local is declared value-less, as the Oak side
			// declares it (declareSpanFields).
			if obj.Size/obj.Elem < spanArrayFieldElements || !localValueless(sig, local) {
				continue
			}
		} else if obj.Size/obj.Elem <= largeArrayElements {
			continue
		}
		if _, shadowed := spans[obj.Name]; shadowed {
			continue
		}
		spans[obj.Name] = obj.Elem
		zeroSpans[obj.Name], localSpans[obj.Name] = true, true
		frameSpans = append(frameSpans, frameSpan{name: obj.Name, offset: obj.Offset, size: obj.Size, elem: obj.Elem})
		if state.writes == nil {
			state.writes = map[string][]*spanWrite{}
		}
		state.writes[obj.Name] = []*spanWrite{{memory: zeroMemory}}
	}
	resultClass, hasResult := contractClass(sig.ReturnType)
	if comp, isComposite := fn.Composites[typeText(sig.ReturnType)]; isComposite && len(comp.Fields) > 0 {
		// A record result of one chunk comes back in x0, of two in x0 and
		// x1 (a0 and a1), each chunk verified in its own run (Verify);
		// larger ones come back through the area x8 addresses, outside the
		// subset.
		if chunk >= int((comp.Size+7)/8) {
			return nil, nil, "a result chunk past the record", false
		}
		resultClass, hasResult = ClassX, true
		if comp.Size > 16 {
			// Returned through memory: the caller passes the result area
			// in x8 (a0 on RV64 is outside the subset). The area is modeled
			// as frame memory at an address of its own, far above the
			// frame and the incoming arguments, so the body's stores through
			// x8 tile it as they tile the frame (registerFrameAccess) and
			// the ret delivers the chunk assembled from its slots, leaf by
			// leaf (docs/spec/94-assembler.md §9).
			if fn.Arch == ArchRV64 {
				return nil, nil, "a record result beyond two register chunks (returned through memory) on RV64", false
			}
			leaves, _, ok := compositeLeaves(fn.Composites, typeText(sig.ReturnType), "", 0, nil)
			if !ok {
				return nil, nil, "a record result whose layout has no leaves", false
			}
			state.regs[8] = frameAddressTerm(resultAreaBase)
			resultArea = leaves
			// The result record's large array fields: span memories of
			// the local the body builds in the result area, as the Oak
			// side declares them (declareLocal), their memory unknown at
			// entry until the fill writes every element (frameSpanAccess).
			for _, field := range resultSpanFields(fn, sig, fn.ResultSlot) {
				if _, shadowed := spans[field.name]; shadowed {
					continue
				}
				spans[field.name] = field.elem
				localSpans[field.name] = true
				frameSpans = append(frameSpans, frameSpan{name: field.name, offset: resultAreaBase + field.offset, size: field.size, elem: field.elem, entry: true})
			}
		}
	}
	_, vectorResult := vectorShape(sig.ReturnType)
	floatResult := 0
	if hasResult && resultClass == ClassV && !vectorResult {
		bits, _, isFloat := contractBits(sig.ReturnType)
		if !isFloat {
			return nil, nil, "no integer result", false
		}
		floatResult = bits // an f32/f64 result: the low lane of v0 at its width
	}
	labels := map[string]int{}
	for index, item := range fn.Items {
		switch it := item.(type) {
		case Label:
			labels[it.Name] = index
		case Align:
			return nil, nil, "alignment directives", false
		}
	}
	exec := &pathExecutor{items: fn.Items, labels: labels, resultClass: resultClass, spans: spans, declared: declared, concrete: concrete != nil, env: concrete, records: composites, arch: fn.Arch, globals: fn.Globals, fn: fn, notes: state.notes, recordSpans: recordSpans, abstractAllPureCalls: abstractAllPure}
	exec.resultReg = Register{Class: resultClass, Num: chunk}
	// The loads are recorded for a body with system instructions: their
	// place among the events is compared (asm/system_effects.go).
	exec.spanReader.record = concrete == nil && hasSystemEffects(fn, nil)
	exec.resultHalf = half
	exec.floatResult = floatResult
	exec.resultChunk = chunk
	exec.resultArea = resultArea
	exec.frameSpans, exec.zeroSpans, exec.localSpans = frameSpans, zeroSpans, localSpans
	if resultArea != nil {
		_, exec.resultChunks, _ = resultComposite(fn, sig)
	}
	if fn.Arch == ArchRV64 {
		exec.resultReg = Register{Class: rv64ResultRegister.Class, Num: rv64ResultRegister.Num + chunk}
		if floatResult != 0 {
			exec.resultReg = rv64FloatResultRegister
		}
	}
	exec.hasResult = hasResult
	exec.loopExits = findLoopsIn(fn.Name, fn.Arch, fn.Items, labels, fn.Callees)
	exec.loopEntries = headerEnteredLoops(exec.loopExits)
	if joins {
		exec.joins = joinPoints(fn.Items, labels)
	}
	result, effects, reason, ok := exec.runAll(state)
	if exec.concreteCallTrapped {
		return trapPath, exec, "", true
	}
	if effects != nil {
		exec.cells, exec.writes, exec.trap = effects.cells, effects.writes, effects.trap
	}
	return result, exec, reason, ok
}

// Span parameters appear in terms under three names: the opaque base
// address `&v`, the length `len(v)`, and the elements `v[k]`. The Oak
// lowering produces the same names for len(v) and v[k]; the base has no
// Oak spelling (a result depending on it can never match).
func spanBaseName(param string) string          { return "&" + param }
func spanLenName(param string) string           { return "len(" + param + ")" }
func spanElemName(param string, k int64) string { return fmt.Sprintf("%s[%d]", param, k) }

// pathBudget bounds the number of paths a body may unfold into; stepBudget
// bounds the instructions executed across all paths, which is what bounds
// the unrolling of counted loops.
const (
	pathBudget = 256
	stepBudget = 1 << 16
	// guardBudget bounds the trap guards a body may meet across its
	// paths. A guard forks nothing — its trapping side is an end, the path
	// continues under the bound — but every store of an unrolled counted
	// loop meets one, and counting them as paths refused the OS pilot's
	// `reset` (two nested counted loops over module constants, a guarded
	// store each iteration: "more paths than the verifier's budget" at
	// 3ba8b5ae, proven at the pilot's pin). The counting had stopped
	// set_clear from unrolling 2048 guarded iterations to the step
	// budget; a counted loop past countedTripLimit trips is inducted now
	// rather than unrolled, so the guards of the loops that do unroll
	// (at most 64 trips a level) get sixteen paths' worth.
	guardBudget = 16 * pathBudget
	// joinedPathBudget bounds the paths of the run that merges at the
	// joins (executeBodyChunkJoining): a fork whose sides meet again
	// costs one merged state, not two paths kept to the end, so the
	// count may run sixteen times as far — a parser's few hundred
	// sequential conditionals (cnf_ite, peek_precedence, the step_*_p
	// family) refused "more paths than the verifier's budget" on the
	// merged run too under the flat budget.
	joinedPathBudget = 16 * pathBudget
	// mergedTermBudget bounds the distinct term nodes a state merged at a
	// join may hold (its registers, slots, cells and write logs): the
	// merged run of a body with hundreds of conditionals over a long
	// write log builds selects on selects whose canonicalization alone
	// ran for minutes and past eight gigabytes (the prover's emit_header
	// under the joined path budget). Past it the body is refused rather
	// than run on.
	mergedTermBudget = 1 << 16
)

// pathLimit is the run's path budget: the joined run's when the paths
// merge at their joins.
func (x *pathExecutor) pathLimit() int {
	if x.joins != nil {
		return joinedPathBudget
	}
	return pathBudget
}

// pathExecutor unfolds a body into its paths: a conditional branch forks
// the state, the taken path continuing at the label under the branch's
// condition and the fall-through under its negation, and the two results
// meet as a select. A branch whose condition folds to a constant follows
// only the decided path — which is how a counted loop unrolls: its
// backward branch compares a counter that is a constant on every
// iteration. A backward branch whose condition is not constant is a loop
// with a data-dependent trip count, outside the subset. The path and step
// budgets bound the unfolding.
type pathExecutor struct {
	tailJumps       []tailJump // non-nil only after tailStepLabels has checked every nonlocal branch
	checkTailFrame  bool       // scalar tail-step proofs require the caller's frame and preserved GPRs at each exit
	spanReader      spanReader
	wordOnlyChecked bool
	wordOnlyRegs    uint32 // GPRs for which only the low word is observable throughout this body
	// appliedCallees records opaque calls in the machine execution, including
	// calls encountered while expanding another callee's Oak body.
	appliedCallees map[string]bool
	// abstractAllPureCalls enables Tier-1 compositional summaries for all pure
	// finite callees regardless of bit-width, avoiding transitive re-inlining
	// along deep call chains.
	abstractAllPureCalls bool
	// hasNonAbstractTrap records whether any trap in exec.trap came from a
	// concrete machine trap path or an expanded callee rather than purely from
	// abstract call:callee:trap applications.
	hasNonAbstractTrap bool
	pureMemo           map[pureCallKey]bool
	// probing: the loop summarizer is running a body once to discover the
	// frame slots its indexed stores reach (summarizeLoop); a call is then
	// a clobber of the caller-saved registers, not summarized (its summary
	// would record its loops and cells a second time).
	probing     bool
	items       []Item
	labels      map[string]int
	arch        string   // the lane
	resultReg   Register // the register ret delivers: w0/x0, or a0 on rv64
	resultClass RegClass
	// floatResult is the width of an f32/f64 result (the low lane of v0),
	// zero for the other result kinds.
	floatResult int
	resultHalf  int             // a vector result: the 64-bit half of v0 delivered (asm/verify_vector.go)
	resultChunk int             // a record result of two chunks: the chunk delivered (0: x0/a0, 1: x1/a1)
	resultArea  []compositeLeaf // a record result returned through memory (x8): its leaves; nil otherwise
	// resultChunks: the words of the result area. One run delivers them
	// all: the ret assembles every word (resultAreaChunks), each path end
	// carries the words past the first, and runAll folds each word along
	// the same fork tree into moreResults.
	resultChunks int
	moreResults  []*term // the area's words past the first, folded over the paths (runAll)
	// reads are the body's reads of span memory through the write log, by
	// node (spanRead), for the aligned fast path's alignReads.
	reads map[*term]spanRead
	// decision proved write by write (decideSpans): the machine's reads
	// over that prefix are the Oak side's (alignReadsBySpan).
	// mergeOverflow records a merge at a join past mergedTermBudget: the
	// run is refused rather than continued path by path (run).
	mergeOverflow bool
	// frameSpans are the large owned arrays read and written as spans
	// (frameSpanAccess); zeroSpans the spans whose entry contents are zero
	// (such an array, on either side); localSpans the spans that are the
	// body's own arrays, whose final memory decideSpans leaves undecided.
	frameSpans []frameSpan
	zeroSpans  map[string]bool
	localSpans map[string]bool
	// carriedCells are the package cells the loop being summarized
	// carries (summarizeLoop), which a call in its body may write;
	// calleeCells memoizes the cells each callee's Oak body assigns.
	carriedCells map[string]bool
	calleeCells  map[string][]string
	// deferMemory asks decideSpans to leave the memory decision of a span
	// whose logs differ in length to deferredSpans (verifyChunk runs the
	// body again merging at the joins first, whose logs align).
	deferMemory   bool
	deferredSpans func() Verdict
	spans         map[string]int64  // span parameter -> element size in bytes
	declared      map[string]int    // parameter -> declared width
	globals       map[string]Global // the globals the body addresses (fn.Globals)
	// recordSpans: span parameters whose elements are records, by name —
	// the element size and the record's scalar leaves (relative to the
	// element), so a field read through an element address is the leaf's
	// select term (docs/spec/94-assembler.md §9).
	recordSpans map[string]recordSpanArg
	// hasResult: the function delivers a scalar result; false for a unit
	// function that writes package state, whose paths return unitResult.
	// cells: the written cells after run, merged across every path.
	hasResult   bool
	cells       map[string]*term
	writes      map[string][]*spanWrite // the span memories written after run (asm/effects.go)
	concrete    bool                    // a witness run: every input is a constant
	loopExits   map[int]loopShape
	loopEntries map[int]loopShape // guaranteed-entry tail loops, keyed by their body header
	callAt      int               // the item index of the call being summarized (loopEvent.at)
	loops       []*loopEvent      // data-dependent loops met, in creation order
	loopStack   []int             // indices of the loops whose bodies are being executed
	// sites: the loop events by the site that created them — a loop head
	// (`loop@<pc>`) or a call whose callee has loops (`call@<line>`) — as
	// the range of indices the site's events occupy. A site reached again
	// on another path reuses them (asm/loops.go, loopSite).
	sites map[string]loopSite
	// The same loop or call site produced incompatible summaries on
	// diverging paths during this execution.
	incompatibleLoopPaths bool
	// joins: each forward conditional branch's immediate post-dominator
	// (joinPoints) — the item where its two paths meet again, at which
	// the executor merges their states into one continuation instead of
	// running each to the end (docs/spec/94-assembler.md §9, joins).
	joins map[int]int
	// stops is the stack of joins being collected: a path reaching the
	// innermost stop parks its state in joined and ends.
	stops  []int
	joined []*symbolicState
	// ends are the paths' outcomes — a result with its effects, or a trap
	// — each under the path's condition; runAll folds them.
	ends []pathEnd
	// loopsInsideMemo caches loopsInside per loop shape (by its body's start).
	loopsInsideMemo map[int]bool
	outgoingMemo    *int64      // outgoingArea, once computed
	bodyJoinsMemo   map[int]int // bodyJoins, once computed
	paths           int
	guards          int // trap guards met across the paths (guardBudget)
	steps           int
	// records: record and union parameters by name (their leaves), env the
	// concrete inputs of a witness run (nil when symbolic).
	records map[string]compositeArg
	env     map[string]uint64
	// fn is the function under verification (its program tables:
	// Callees, Records, Constants); summarized names the callees taken at
	// their Oak bodies (summarizeCall), freshSyms the unknowns those
	// summaries introduced (the unspecified upper bits of a result), and
	// callSites counts them for naming.
	fn         *Function
	summarized []string
	freshSyms  map[string]int
	// trap is the condition under which the machine traps (pathEffects.trap
	// of the whole body): the equivalence is decided outside it.
	trap                *term
	callTraps           *term
	concreteCallTrapped bool
	callSites           int
	// notes is the record every path shares (pathNotes): the shift
	// count guards, read by the verdict's lowering.
	notes *pathNotes
	// freshCount numbers the unspecified lane values of the RV64 vector
	// model (asm/rv64_verify_vector.go freshLane).
	freshCount int
	// System effects (asm/system_effects.go): sysSeen once any path ran a
	// system instruction as an event, controlSeen once any path forked,
	// summarized a loop or made a call (the two never meet in one body:
	// the later of them is refused), sysEnds the paths that reached their
	// end, and sysTrace the events of the last of them.
	sysSeen, controlSeen bool
	sysEnds              int
	sysTrace             []*sysEvent
	// cellRead: a package cell was loaded (its place among the events is
	// not recorded, so a body with events that reads one is trusted).
	cellRead bool
	// Ordering and fences (asm/ordering.go): the instruction whose form
	// the span access being executed takes, what the body's accesses
	// provide span by span, the fences its callees' summaries passed over
	// by call site, and the Oak lowering the verdict was decided against.
	accessMnemonic string
	orderMerged    bool
	orderSupplies  map[string]*orderSupply
	fenceSites     map[int]string
	fenceConflict  bool
	oakSide        *oakLowering
}

// compositeArg is a record or union parameter: its scalar leaves and size
// (chunks up to 16 bytes, by reference beyond).
type compositeArg struct {
	leaves []compositeLeaf
	size   int64
}

// compositeLeaf is one scalar member of a composite, named by its access
// path from the parameter (the Oak side spells the same names).
type compositeLeaf struct {
	name   string
	offset int64
	width  int
	signed bool
	// scalar is the leaf's scalar type as the layout spells it (u8, Bool,
	// f32), for a reader that asks more than the width: the witness
	// edges leave a Bool and a float as the grid has them (witnessEdges).
	scalar string
	// guards: the union tags that must hold for this leaf to be live (a
	// payload of a tagged union overlaps the other variants' payloads; in
	// memory only the active one is there).
	guards []leafGuard
}

type leafGuard struct {
	tag   string // the tag leaf's name
	value int64
}

// guarded selects the leaf's term when every guarding tag holds, zero
// otherwise (the value the other variants' bytes take in the model and in
// constructed values).
func (leaf compositeLeaf) guarded(t *term, tagTerm func(name string) *term) *term {
	for _, guard := range leaf.guards {
		cond := truncate(cmpTerm("eq", tagTerm(guard.tag), constTerm(uint64(guard.value), 32)), 1)
		t = iteTerm(cond, t, constTerm(0, t.width))
	}
	return t
}

// compositeLeaves flattens a composite type (asm.Function.Composites) into
// its scalar leaves at their offsets: fields, nested composites, array
// elements. Bool fields (the 4-byte C enum whose upper bits the model
// cannot constrain) and floating-point fields are outside the subset.
func compositeLeaves(comps map[string]Composite, typeName, prefix string, base int64, guards []leafGuard) ([]compositeLeaf, string, bool) {
	comp, known := comps[typeName]
	if !known {
		return nil, fmt.Sprintf("the composite %s (no layout)", typeName), false
	}
	var out []compositeLeaf
	for _, field := range comp.Fields {
		at := base + field.Offset
		fieldGuards := guards
		if comp.Variants != nil && field.Name != "tag" {
			fieldGuards = append(append([]leafGuard{}, guards...), leafGuard{tag: prefix + ".tag", value: comp.Variants[field.Name]})
		}
		switch {
		case field.Scalar != "":
			// A Bool field is the 4-byte C enum holding 0 or 1: a 1-bit leaf
			// whose zero-extension is the field's whole word.
			width, signed, ok := contractBits(&ast.Identifier{Value: field.Scalar})
			if !ok || (int64(width) != field.Size*8 && field.Scalar != "Bool") {
				return nil, fmt.Sprintf("a field of type %s at the boundary", field.Scalar), false
			}
			out = append(out, compositeLeaf{name: prefix + "." + field.Name, offset: at, width: width, signed: signed, scalar: field.Scalar, guards: fieldGuards})
		case field.Type != "":
			nested, reason, ok := compositeLeaves(comps, field.Type, prefix+"."+field.Name, at, fieldGuards)
			if !ok {
				return nil, reason, false
			}
			out = append(out, nested...)
		case field.Length > 0:
			stride := field.Size / field.Length
			for k := int64(0); k < field.Length; k++ {
				elemName := fmt.Sprintf("%s.%s[%d]", prefix, field.Name, k)
				if field.Name == "" {
					// An owned array as a value (docs/spec/94-assembler.md
					// §9, forty-eighth increment): the composite is the
					// array itself, its leaves the elements `p[k]`, as the
					// Oak side names them (aggregateFrom).
					elemName = fmt.Sprintf("%s[%d]", prefix, k)
				}
				if field.ElemType != "" {
					nested, reason, ok := compositeLeaves(comps, field.ElemType, elemName, at+k*stride, fieldGuards)
					if !ok {
						return nil, reason, false
					}
					out = append(out, nested...)
					continue
				}
				width, signed, ok := contractBits(&ast.Identifier{Value: field.Elem})
				if !ok || (int64(width) != stride*8 && field.Elem != "Bool") {
					return nil, fmt.Sprintf("an array of %s at the boundary", field.Elem), false
				}
				out = append(out, compositeLeaf{name: elemName, offset: at + k*stride, width: width, signed: signed, scalar: field.Elem, guards: fieldGuards})
			}
		default:
			return nil, "a composite field of unknown shape", false
		}
	}
	return out, "", true
}

// chunkTerm assembles register chunk k of a composite from its leaves: each
// leaf zero-extended and shifted to its byte offset within the chunk
// (little-endian); padding bytes are zero in the model, which the Oak body
// never reads.
func chunkTerm(leaves []compositeLeaf, k int64, input func(name string, width int) *term) *term {
	var chunk *term
	tagTerm := func(name string) *term { return input(name, 32) }
	for _, leaf := range leaves {
		if leaf.offset < 8*k || leaf.offset >= 8*k+8 {
			continue
		}
		placed := zeroExtend(leaf.guarded(input(leaf.name, leaf.width), tagTerm), 64)
		if shift := (leaf.offset - 8*k) * 8; shift > 0 {
			placed = binaryTerm("shl", placed, constTerm(uint64(shift), 64))
		}
		if chunk == nil {
			chunk = placed
		} else {
			chunk = binaryTerm("or", chunk, placed)
		}
	}
	if chunk == nil {
		return constTerm(0, 64)
	}
	return chunk
}

// definedMask is the bit mask of the cells the leaves inside chunk k
// occupy — what a callee's result defines: a Bool's whole 4-byte cell (the
// C enum, written as a word holding 0 or 1), every other leaf its width.
// The rest of the chunk is padding the ABI leaves unspecified.
func definedMask(leaves []compositeLeaf, k int64) uint64 {
	var m uint64
	for _, leaf := range leaves {
		if leaf.offset < 8*k || leaf.offset >= 8*k+8 {
			continue
		}
		cell := leaf.width
		if cell == 1 {
			cell = 32
		}
		m |= mask(cell) << uint((leaf.offset-8*k)*8)
	}
	return m
}

// leafMask is the bit mask of the leaves inside chunk k (the bytes a
// comparison of chunks may look at).
func leafMask(leaves []compositeLeaf, k int64) uint64 {
	var m uint64
	for _, leaf := range leaves {
		if leaf.offset < 8*k || leaf.offset >= 8*k+8 {
			continue
		}
		m |= mask(leaf.width) << uint((leaf.offset-8*k)*8)
	}
	return m
}

func (s *symbolicState) clone() *symbolicState {
	regs := make(map[int]*term, len(s.regs))
	for reg, value := range s.regs {
		regs[reg] = value
	}
	var invalidEntryGPR map[int]bool
	if len(s.invalidEntryGPR) != 0 {
		invalidEntryGPR = make(map[int]bool, len(s.invalidEntryGPR))
		for reg := range s.invalidEntryGPR {
			invalidEntryGPR[reg] = true
		}
	}
	frame := make(map[int64]frameSlot, len(s.frame))
	for addr, slot := range s.frame {
		frame[addr] = slot
	}
	var vregs map[int]vecValue
	if s.vregs != nil {
		vregs = make(map[int]vecValue, len(s.vregs))
		for reg, value := range s.vregs {
			vregs[reg] = value
		}
	}
	var globals map[string]*term
	if len(s.globals) > 0 {
		globals = make(map[string]*term, len(s.globals))
		for name, value := range s.globals {
			globals[name] = value
		}
	}
	var fregs map[int]*term
	if s.fregs != nil {
		fregs = make(map[int]*term, len(s.fregs))
		for reg, value := range s.fregs {
			fregs[reg] = value
		}
	}
	var rvcfg *rvVectorConfigVerify
	if s.rvcfg != nil {
		cfg := *s.rvcfg
		rvcfg = &cfg
	}
	var bounds map[int]uint64
	if len(s.bounds) > 0 {
		bounds = make(map[int]uint64, len(s.bounds))
		for reg, bound := range s.bounds {
			bounds[reg] = bound
		}
	}
	var termBounds map[*term]uint64
	if len(s.termBounds) > 0 {
		termBounds = make(map[*term]uint64, len(s.termBounds))
		for t, bound := range s.termBounds {
			termBounds[t] = bound
		}
	}
	return &symbolicState{arch: s.arch, regs: regs, invalidEntryGPR: invalidEntryGPR, flags: s.flags, disp: s.disp, frame: frame, vregs: vregs, fregs: fregs, rvcfg: rvcfg, globals: globals, writes: cloneWrites(s.writes), unknownFrom: s.unknownFrom, bounds: bounds, notes: s.notes, termBounds: termBounds, path: s.path, trapped: s.trapped, sysEvents: s.sysEvents[:len(s.sysEvents):len(s.sysEvents)], orderLog: s.orderLog[:len(s.orderLog):len(s.orderLog)]}
}

// pathNode is one fork on a path: the condition (1 bit) the path took
// there, which side of the fork it is, and the fork itself (one mark per
// fork, shared by its two sides), so two paths' relation is structural:
// they are exclusive when they left one fork on different sides.
type pathNode struct {
	parent *pathNode
	cond   *term
	fork   *forkMark // nil for a join node: the disjunction of the paths merged there
	side   bool
	term   *term // the conjunction down to here, built on demand
}

// forkMark identifies one fork: the branch's position and its condition
// (the taken side's, at the width the branch produced it). A field keeps
// every mark a distinct allocation (pointers to zero-size values may
// coincide).
type forkMark struct {
	pc   int
	cond *term
}

// assume narrows the path to one side of a fork: the inputs on which cond
// (its low bit) holds.
func (s *symbolicState) assume(cond *term, fork *forkMark, side bool) {
	s.path = &pathNode{parent: s.path, cond: truncate(cond, 1), fork: fork, side: side}
}

// pathCondition is the path's condition: the conjunction of the branches
// it took, nil before the first fork.
func (s *symbolicState) pathCondition() *term {
	return s.path.condition()
}

func (n *pathNode) condition() *term {
	if n == nil {
		return nil
	}
	if n.term == nil {
		if parent := n.parent.condition(); parent != nil {
			n.term = binaryTerm("and", parent, n.cond)
		} else {
			n.term = n.cond
		}
	}
	return n.term
}

// exclusive reports whether two paths cannot both be taken: they left
// one fork on different sides. Otherwise one is a prefix of the other —
// the same path, reaching a site again (an unrolled iteration's call).
func (n *pathNode) exclusive(other *pathNode) bool {
	sides := map[*forkMark]bool{}
	for at := other; at != nil; at = at.parent {
		if at.fork != nil {
			sides[at.fork] = at.side
		}
	}
	for at := n; at != nil; at = at.parent {
		if at.fork == nil {
			continue // a join: the paths it merged are told apart by their forks
		}
		if side, shared := sides[at.fork]; shared && side != at.side {
			return true
		}
	}
	return false
}

// conditionBelow is the conjunction of the branches taken below parent
// (nil when none): the path's condition relative to the fork that ends
// at a join.
func (n *pathNode) conditionBelow(parent *pathNode) *term {
	var cond *term
	for at := n; at != nil && at != parent; at = at.parent {
		if cond == nil {
			cond = at.cond
		} else {
			cond = binaryTerm("and", at.cond, cond)
		}
	}
	return cond
}

// noteTrapGuard records, on the path that falls through a `b.hs <trap>`
// reading `cmp wI, #K`, that wI < K: the index bound of a frame array.
func (s *symbolicState) noteTrapGuard(instr Instruction) {
	if instr.Mnemonic == "bgeu" && len(instr.Operands) == 3 {
		// The RV64 lane's guard: `li rK, K; bgeu rI, rK, trap` bounds rI
		// below K on the fall-through path (the shift count guard,
		// nativegen/rv64.go).
		index, okI := instr.Operands[0].(Register)
		limit, okK := instr.Operands[1].(Register)
		if !okI || !okK {
			return
		}
		bound, ok := s.read(limit)
		if !ok || bound.kind != termConst {
			return
		}
		if s.bounds == nil {
			s.bounds = map[int]uint64{}
		}
		s.bounds[index.Num] = bound.value
		if value, ok := s.read(index); ok {
			if s.termBounds == nil {
				s.termBounds = map[*term]uint64{}
			}
			s.termBounds[value] = bound.value
		}
		return
	}
	f := s.flags
	if instr.Mnemonic != "b." || (instr.Cond != "hs" && instr.Cond != "cs") || f == nil || f.unknown || f.float || f.cond != nil || f.indexReg < 0 || f.kind != "" {
		return
	}
	value, held := s.regs[f.indexReg]
	if !held || !equalTerms(truncate(value, f.width), f.left) {
		return
	}
	s.noteIndexBelow(f.indexReg, f.bound)
}

// noteIndexBelow records that register index holds a value below bound:
// the index bound of a frame array (registerFrameAccess).
func (s *symbolicState) noteIndexBelow(index int, bound uint64) {
	if s.bounds == nil {
		s.bounds = map[int]uint64{}
	}
	if old, known := s.bounds[index]; !known || bound < old {
		s.bounds[index] = bound
	}
	if s.arch == ArchRV64 {
		if value, held := s.regs[index]; held {
			if s.termBounds == nil {
				s.termBounds = map[*term]uint64{}
			}
			if old, known := s.termBounds[value]; !known || bound < old {
				s.termBounds[value] = bound
			}
		}
	}
}

// noteBranchBound records, on the side of a fork that a compare against a
// constant decides, the index bound the branch establishes — `cmp wI, #K;
// b.hs L` bounds wI below K on the fall-through side, `b.lo L` on the
// taken side, `b.hi`/`b.ls` below K+1 — the fact a trap guard gives
// (noteTrapGuard) when the guard is a source conditional instead
// (docs/spec/94-assembler.md §9 "Check elision": an element access under
// the conditional that proves it keeps the frame array a memory).
func noteBranchBound(instr Instruction, taken, fallThrough *symbolicState) {
	if taken != nil {
		taken.noteBranchIndexBound(instr, true)
	}
	if fallThrough != nil {
		fallThrough.noteBranchIndexBound(instr, false)
	}
}

// noteBranchIndexBound learns only on the selected side. Flags may still
// describe a register's old value: a non-flag-setting write between cmp
// and the branch must not constrain the replacement value. A 32-bit
// comparison must not constrain unspecified high bits of its x view.
func (s *symbolicState) noteBranchIndexBound(instr Instruction, taken bool) {
	if instr.Mnemonic == "bgeu" || instr.Mnemonic == "bltu" {
		if len(instr.Operands) != 3 {
			return
		}
		index, okI := instr.Operands[0].(Register)
		limit, okK := instr.Operands[1].(Register)
		if !okI || !okK {
			return
		}
		bound, ok := s.read(limit)
		if !ok || bound.kind != termConst {
			return
		}
		if taken == (instr.Mnemonic == "bltu") {
			s.noteIndexBelow(index.Num, bound.value)
		}
		return
	}
	f := s.flags
	if instr.Mnemonic != "b." || f == nil || f.unknown || f.float || f.cond != nil || f.indexReg < 0 || f.kind != "" {
		return
	}
	value, held := s.regs[f.indexReg]
	if !held || !equalTerms(truncate(value, f.width), f.left) ||
		(f.width == 32 && !equalTerms(value, zeroExtend(f.left, 64))) {
		return
	}
	if f.right.kind != termConst {
		return
	}
	bound := f.right.value
	switch instr.Cond {
	case "hs", "cs":
		if !taken {
			s.noteIndexBelow(f.indexReg, bound)
		}
	case "lo", "cc":
		if taken {
			s.noteIndexBelow(f.indexReg, bound)
		}
	case "hi":
		if !taken && bound < ^uint64(0) {
			s.noteIndexBelow(f.indexReg, bound+1)
		}
	case "ls":
		if taken && bound < ^uint64(0) {
			s.noteIndexBelow(f.indexReg, bound+1)
		}
	}
}

// frameAccess executes a load or store through the sp frame: the address
// is entry-relative (-disp + offset), pre-index moves sp first and
// post-index after, exactly as the seam checker computes it. Stores record
// the term at the slot; loads read back a slot stored with the same width.
func (x *pathExecutor) frameAccess(instr Instruction, state *symbolicState) (string, bool) {
	mem := instr.Operands[len(instr.Operands)-1].(Memory)
	if mem.Index != nil {
		return "indexed frame access", false
	}
	var addr int64
	switch mem.Mode {
	case MemPreIndex:
		state.disp -= mem.Offset
		addr = -state.disp
	case MemPostIndex:
		addr = -state.disp
		defer func() { state.disp -= mem.Offset }()
	default:
		addr = -state.disp + mem.Offset
		if fs, off, in := x.frameSpanAt(mem.Offset); in {
			return x.frameSpanAccess(instr, state, fs, off, mem)
		}
	}
	return x.frameAccessAt(instr, state, addr)
}

// frameAccessAt executes a load or store of the frame at an entry-relative
// address. Stores tile the frame: a slot records the term stored at its
// width, and a store over part of an older slot keeps the untouched bytes
// as aligned pieces. A load reads back one slot, a sub-range of it, or the
// exact concatenation of adjacent pieces (Oak.AssemblerSemantics.storeSlot
// / loadSlot_storeSlot, extended byte-wise), zero- or sign-extending into
// its register as the mnemonic says.
func (x *pathExecutor) frameAccessAt(instr Instruction, state *symbolicState, addr int64) (string, bool) {
	regs := registerOperands(instr.Operands[:len(instr.Operands)-1])
	if len(regs) == 0 || isAtomic(instr.Mnemonic) || isExclusiveStore(instr.Mnemonic) || instr.Mnemonic == "ldpsw" {
		return "a frame access outside the modeled subset (" + instr.Mnemonic + ")", false
	}
	if regs[0].Class == ClassV {
		return x.vectorFrameAccessAt(instr, state, addr, regs)
	}
	for _, reg := range regs {
		if reg.Class == ClassV {
			return "a vector-register frame access", false
		}
	}
	size := memorySize(instr.Mnemonic, regs[0].Class)
	if len(regs) == 2 {
		size /= 2 // ldp/stp: one slot per register
	}
	if state.frame == nil {
		state.frame = map[int64]frameSlot{}
	}
	if isStoreMnemonic(instr.Mnemonic) {
		for i, reg := range regs {
			value, ok := state.read(reg)
			if !ok {
				return "unbound register read", false
			}
			state.storeSlot(addr+int64(i)*size, truncate(value, int(size)*8), size)
		}
		return "", true
	}
	for i, reg := range regs {
		value, ok := x.loadFrame(state, addr+int64(i)*size, size)
		if !ok {
			value, ok = state.opaqueSlot(addr+int64(i)*size, size)
		}
		if !ok {
			return "a load from a frame slot never stored on this path", false
		}
		if isSignExtendingLoad(instr.Mnemonic) {
			state.write(reg, extendTerm(value, int(size)*8, widthOf(reg.Class), true))
		} else {
			state.write(reg, zeroExtend(value, widthOf(reg.Class)))
		}
	}
	return "", true
}

// loadFrame reads size bytes at addr from the frame. A byte no store on
// the path reached is unspecified — the padding of a record chunk stored
// at a narrower width, the payload bytes of a union variant not
// constructed — and becomes a fresh unknown (`frame#<addr>`, zero in a
// witness run) that later loads of the same byte see again; the Oak side
// never reads such a byte, so the unknown can only fail a proof, never
// forge one. A byte that lies inside no frame slot at all (a read outside
// the declared frame) is still refused.
func (x *pathExecutor) loadFrame(state *symbolicState, addr, size int64) (*term, bool) {
	if value, ok := x.resultSpanLoad(state, addr, size); ok {
		return value, true
	}
	if value, ok := state.loadSlot(addr, size); ok {
		return value, true
	}
	if state.frame == nil {
		state.frame = map[int64]frameSlot{}
	}
	for b := addr; b < addr+size; b++ {
		covered := false
		for start, slot := range state.frame {
			if start <= b && b < start+int64(slot.width) {
				covered = true
				break
			}
		}
		if covered {
			continue
		}
		var fresh *term
		if x.concrete {
			fresh = constTerm(0, 8)
		} else {
			name := fmt.Sprintf("frame#%d", b)
			if x.freshSyms == nil {
				x.freshSyms = map[string]int{}
			}
			if _, known := x.freshSyms[name]; !known {
				x.freshSyms[name] = 8
				x.declared[name] = 8
			}
			fresh = paramTerm(name, 8)
		}
		state.storeSlot(b, fresh, 1)
	}
	return state.loadSlot(addr, size)
}

// storeSlot records size bytes at addr, splitting any older slot the store
// partly covers into its untouched aligned pieces (little-endian: the low
// bytes of a slot's term are the lower addresses).
func (s *symbolicState) storeSlot(addr int64, value *term, size int64) {
	for start, slot := range s.frame {
		end := start + int64(slot.width)
		if end <= addr || start >= addr+size {
			continue
		}
		delete(s.frame, start)
		if start < addr {
			s.storePieces(start, addr-start, slot.value)
		}
		if end > addr+size {
			skip := addr + size - start
			s.storePieces(addr+size, end-(addr+size), truncate(binaryTerm("shr", slot.value, constTerm(uint64(skip*8), slot.value.width)), int(end-(addr+size))*8))
		}
	}
	s.frame[addr] = frameSlot{value: value, width: int(size)}
}

// storePieces stores a byte range as maximal naturally aligned power-of-two
// pieces of a term whose low byte is the range's first byte.
func (s *symbolicState) storePieces(addr, size int64, value *term) {
	off := int64(0)
	for off < size {
		piece := int64(8)
		for piece > 1 && ((addr+off)%piece != 0 || off+piece > size) {
			piece /= 2
		}
		part := truncate(binaryTerm("shr", value, constTerm(uint64(off*8), value.width)), int(piece)*8)
		s.frame[addr+off] = frameSlot{value: part, width: int(piece)}
		off += piece
	}
}

// loadSlot reads size bytes at addr: a stored slot, a sub-range of one, or
// the concatenation of the pieces tiling the range exactly.
func (s *symbolicState) loadSlot(addr, size int64) (*term, bool) {
	if slot, exact := s.frame[addr]; exact && int64(slot.width) == size {
		return slot.value, true
	}
	var result *term
	cursor := addr
	for cursor < addr+size {
		found := false
		for start, slot := range s.frame {
			end := start + int64(slot.width)
			if start <= cursor && cursor < end {
				take := end - cursor
				if take > addr+size-cursor {
					take = addr + size - cursor
				}
				// The piece is placed as packLanes places a lane — masked to
				// its width at the full width — so a word assembled from byte
				// slots is a recognizable pack of them (unpackLane).
				shifted := slot.value
				if cursor > start {
					shifted = binaryTerm("shr", slot.value, constTerm(uint64((cursor-start)*8), slot.value.width))
				}
				piece := truncate(shifted, int(take)*8)
				placed := widenLane(piece, int(take)*8, int(size)*8)
				if cursor > addr {
					placed = binaryTerm("shl", placed, constTerm(uint64((cursor-addr)*8), int(size)*8))
				}
				if result == nil {
					result = placed
				} else {
					result = binaryTerm("or", result, placed)
				}
				cursor += take
				found = true
				break
			}
		}
		if !found {
			return nil, false
		}
	}
	return result, true
}

// frameAddressOf reads a term as an entry-relative frame address: the
// reserved parameter `sp#A` (what `add xN, sp, #imm` yields), or such a
// term plus constants (an element or field offset that folded).
func frameAddressOf(t *term) (int64, bool) {
	switch t.kind {
	case termParam:
		if strings.HasPrefix(t.name, "sp#") {
			addr, err := strconv.ParseInt(strings.TrimPrefix(t.name, "sp#"), 10, 64)
			return addr, err == nil
		}
	case termBinary:
		if t.op != "add" {
			return 0, false
		}
		if base, ok := frameAddressOf(t.left); ok && t.right.kind == termConst {
			return base + int64(t.right.value), true
		}
		if base, ok := frameAddressOf(t.right); ok && t.left.kind == termConst {
			return base + int64(t.left.value), true
		}
	}
	return 0, false
}

// frameAddressTerm names a frame address.
func frameAddressTerm(addr int64) *term { return paramTerm(fmt.Sprintf("sp#%d", addr), 64) }

// resultAreaBase is the entry-relative address the executor gives the
// result area a caller passes in x8: far above any frame or incoming
// argument, so the area's slots never meet the function's own.
const resultAreaBase = int64(1) << 40

// resultAreaChunks assembles every word of a record result returned
// through memory from the slots the body stored in the x8 area: every
// leaf in a word read at its offset and width, placed at its bit
// position; a leaf the body never stored leaves the word undefined. One
// run of the paths delivers all the words (a 256-byte Bits value is
// thirty-two), where a run per word ran the whole pipeline that many
// times deciding nothing past the first it had not decided already.
func (x *pathExecutor) resultAreaChunks(state *symbolicState) ([]*term, string, bool) {
	var missing string
	chunks := make([]*term, x.resultChunks)
	for k := range chunks {
		chunks[k] = chunkTerm(x.resultArea, int64(k), func(name string, width int) *term {
			for _, leaf := range x.resultArea {
				if leaf.name != name {
					continue
				}
				size := (int64(leaf.width) + 7) / 8
				if fs, off, in := x.resultSpanAt(resultAreaBase + leaf.offset); in && size == fs.elem && off%fs.elem == 0 {
					// An element of a result span: the log at its index
					// over the unknown entry memory (zero once the fill
					// is complete, collapseZeroFill).
					index := constTerm(uint64(off/fs.elem), 32)
					return truncate(x.spanReader.memoryAt(state.writes[fs.name], index, selectTerm(fs.name, index, int(fs.elem)*8)), width)
				}
				value, ok := state.loadSlot(resultAreaBase+leaf.offset, size)
				if !ok {
					missing = name
					return constTerm(0, width)
				}
				return truncate(value, width)
			}
			missing = name
			return constTerm(0, width)
		})
	}
	if missing != "" {
		return nil, fmt.Sprintf("the result field %s was never stored to the result area", missing), false
	}
	return chunks, "", true
}

// registerFrameAccess executes a load or store whose base register holds a
// frame address (an array or record element in the frame): the address is
// the base's plus the offset, or plus a constant index scaled — a symbolic
// index names no single slot and leaves the body outside the subset.
func (x *pathExecutor) registerFrameAccess(instr Instruction, state *symbolicState, mem Memory, base int64) (string, bool) {
	if mem.Mode != MemOffset {
		return "a frame address moved by pre/post-index", false
	}
	addr := base + mem.Offset
	if fs, off, in := x.resultSpanAt(addr); in {
		return x.frameSpanAccess(instr, state, fs, off, mem)
	}
	if fs, off, in := x.frameSpanAt(addr + state.disp); in {
		return x.frameSpanAccess(instr, state, fs, off, mem)
	}
	if mem.Index != nil {
		index, ok := state.read(*mem.Index)
		if !ok {
			return "unbound register read", false
		}
		if index.kind != termConst {
			// A store at a data-dependent index into a frame array (a loop
			// filling a tail buffer). Under the checker's index guard
			// (`cmp wI, #K; b.hs <trap>`, state.bounds) the store names K
			// possible slots and each takes the value under the condition
			// that the index selects it — the frame array as a memory, so
			// the slots stay loop-carried state. Without the bound, or over
			// slots the frame does not hold whole, every slot from the
			// array's base up is forgotten and reads there become opaque
			// symbols (an evidence verdict at most). A load at such an index
			// stays outside the subset.
			if !isStoreMnemonic(instr.Mnemonic) {
				// A load at a guarded index reads the elements merged
				// under the index (docs/spec/94-assembler.md §8, frame
				// loads at a data-dependent index; Oak.FrameIndex), as
				// the Oak side reads an array element under a symbolic
				// index (elementUnderIndex).
				if bound, isBounded := state.bounds[mem.Index.Num]; isBounded {
					return x.boundedFrameLoad(instr, state, addr, truncate(index, 32), bound, mem.Shift)
				}
				return "a frame load at a data-dependent index (the index is not guarded)", false
			}
			if bound, isBounded := state.bounds[mem.Index.Num]; isBounded && x.boundedFrameStore(instr, state, addr, truncate(index, 32), bound, mem.Shift) {
				return "", true
			}
			state.forgetFrameFrom(addr)
			return "", true
		}
		addr += int64(index.value&mask(32)) << uint(mem.Shift)
	}
	return x.frameAccessAt(instr, state, addr)
}

// boundedFrameStore performs a store at a symbolic element index below
// bound into the frame array at base: element e's bytes, inside one slot
// the frame holds, take ite(index = e, value, old) in place, the slot
// keeping its width. It reports false — nothing written — when an element
// lies in no single slot.
func (x *pathExecutor) boundedFrameStore(instr Instruction, state *symbolicState, base int64, index *term, bound uint64, shift int) bool {
	regs := registerOperands(instr.Operands[:len(instr.Operands)-1])
	if len(regs) != 1 || regs[0].Class == ClassV || isPairAccess(instr.Mnemonic) {
		return false
	}
	size := memorySize(instr.Mnemonic, regs[0].Class)
	if int64(1)<<uint(shift) != size || bound > 64 {
		return false
	}
	value, ok := state.read(regs[0])
	if !ok {
		return false
	}
	return state.boundedFrameStoreAt(base, index, bound, size, truncate(value, int(size)*8))
}

// boundedFrameStoreAt is boundedFrameStore's store proper: value, size
// bytes wide, into element index (below bound) of the frame array at
// base, each element taking ite(index = e, value, old) in its slot.
func (state *symbolicState) boundedFrameStoreAt(base int64, index *term, bound uint64, size int64, value *term) bool {
	type target struct {
		start int64
		slot  frameSlot
		at    int64
	}
	targets := make([]target, 0, bound)
	for e := uint64(0); e < bound; e++ {
		at := base + int64(e)*size
		found := false
		for start, slot := range state.frame {
			if start <= at && at+size <= start+int64(slot.width) {
				targets = append(targets, target{start: start, slot: slot, at: at})
				found = true
				break
			}
		}
		if !found {
			return false
		}
	}
	for e, t := range targets {
		cond := truncate(cmpTerm("eq", index, constTerm(uint64(e), 32)), 1)
		slot := state.frame[t.start] // the slot as updated by earlier elements
		width := slot.width * 8
		if int64(slot.width) == size {
			state.frame[t.start] = frameSlot{value: iteTerm(cond, value, slot.value), width: slot.width}
			continue
		}
		offset := uint64((t.at - t.start) * 8)
		old := truncate(binaryTerm("shr", slot.value, constTerm(offset, width)), int(size)*8)
		chosen := zeroExtend(iteTerm(cond, value, old), width)
		kept := binaryTerm("and", slot.value, constTerm(^(mask(int(size)*8)<<offset)&mask(width), width))
		state.frame[t.start] = frameSlot{value: binaryTerm("or", kept, binaryTerm("shl", chosen, constTerm(offset, width))), width: slot.width}
	}
	return true
}

// boundedFrameLoad performs a load at a symbolic element index below
// bound from the frame array at base: the elements the frame holds,
// merged under `index == e` from the last element down — the same fold
// as the Oak side's elementUnderIndex, so on an index at or past the
// bound (the path the guard's trap removes) both sides read the last
// element and no mismatch is invented there (Oak.FrameIndex.chain_select,
// chain_beyond). The value is then extended as the load extends it.
func (x *pathExecutor) boundedFrameLoad(instr Instruction, state *symbolicState, base int64, index *term, bound uint64, shift int) (string, bool) {
	regs := registerOperands(instr.Operands[:len(instr.Operands)-1])
	if len(regs) != 1 || regs[0].Class == ClassV || isPairAccess(instr.Mnemonic) {
		return "a frame load at a data-dependent index (" + instr.Mnemonic + ")", false
	}
	size := memorySize(instr.Mnemonic, regs[0].Class)
	if int64(1)<<uint(shift) != size || bound == 0 || bound > 64 {
		return "a frame load at a data-dependent index (the guard's bound or the scale is outside the subset)", false
	}
	if state.unknownFrom != nil && base+int64(bound)*size > *state.unknownFrom {
		return "a frame load at a data-dependent index into the frame's unknown region", false
	}
	merged, reason, ok := x.mergedFrameElements(state, base, index, bound, size)
	if !ok {
		return reason, false
	}
	if isSignExtendingLoad(instr.Mnemonic) {
		state.write(regs[0], extendTerm(merged, int(size)*8, widthOf(regs[0].Class), true))
	} else {
		state.write(regs[0], zeroExtend(merged, widthOf(regs[0].Class)))
	}
	return "", true
}

// mergedFrameElements reads the bound elements of size bytes at base,
// merged under `index == e` from the last element down, the last the
// default (Oak.FrameIndex) — the value of a frame load at a guarded
// data-dependent index on either lane.
func (x *pathExecutor) mergedFrameElements(state *symbolicState, base int64, index *term, bound uint64, size int64) (*term, string, bool) {
	if bound == 0 || bound > 64 {
		return nil, "a frame load at a data-dependent index (the guard's bound is outside the subset)", false
	}
	if state.unknownFrom != nil && base+int64(bound)*size > *state.unknownFrom {
		return nil, "a frame load at a data-dependent index into the frame's unknown region", false
	}
	var merged *term
	for e := int64(bound) - 1; e >= 0; e-- {
		value, ok := x.loadFrame(state, base+e*size, size)
		if !ok {
			return nil, "a frame load at a data-dependent index over a slot never stored on this path", false
		}
		value = truncate(value, int(size)*8)
		if merged == nil {
			merged = value // the last element: the default beyond the bound
			continue
		}
		merged = iteTerm(cmpTerm("eq", index, constTerm(uint64(e), 32)), value, merged)
	}
	return merged, "", true
}

// opaqueSlot is the value of a slot in the forgotten region: a fresh
// symbol per address and width, the same on every read.
func (s *symbolicState) opaqueSlot(addr, size int64) (*term, bool) {
	if s.unknownFrom == nil || addr < *s.unknownFrom {
		return nil, false
	}
	return paramTerm(fmt.Sprintf("frame#%d", addr), int(size)*8), true
}

// forgetFrameFrom drops every frame slot at or above addr and marks the
// region unknown: a later load there reads an opaque symbol `frame#addr`.
func (s *symbolicState) forgetFrameFrom(addr int64) {
	for start := range s.frame {
		if start >= addr {
			delete(s.frame, start)
		}
	}
	if s.unknownFrom == nil || *s.unknownFrom > addr {
		at := addr
		s.unknownFrom = &at
	}
}

// trapPath marks a path that ends in a trap (brk): it yields no result and
// is dropped from the fork that reached it. A body that traps on every
// path has no result to verify.
var trapPath = &term{kind: termConst, width: 64}

// cellWidth is the width a global's cell is modeled at: its storage width,
// except a Bool, whose C cell holds 0 or 1 in a word — one bit, zero-extended
// on a load and truncated on a store (Oak's typing keeps a Bool 0 or 1).
func cellWidth(global Global) int {
	if global.Type == "Bool" {
		return 1
	}
	return global.Bits
}

// cellEntry is a global's value on entry: the parameter `global:NAME`.
func cellEntry(name string, global Global) *term {
	return paramTerm(globalParam(name), cellWidth(global))
}

// mergeCells joins the written cells of a fork's two paths: a cell written
// on one side only meets its entry value on the other.
func (x *pathExecutor) mergeCells(cond *term, taken, fallThrough map[string]*term) map[string]*term {
	if len(taken) == 0 && len(fallThrough) == 0 {
		return nil
	}
	merged := map[string]*term{}
	for name := range taken {
		merged[name] = nil
	}
	for name := range fallThrough {
		merged[name] = nil
	}
	for name := range merged {
		t, f := taken[name], fallThrough[name]
		if t == nil {
			t = cellEntry(name, x.globals[name])
		}
		if f == nil {
			f = cellEntry(name, x.globals[name])
		}
		merged[name] = iteTerm(cond, t, f)
	}
	return merged
}

// globalStore executes a store through a global's address: the cell takes
// the stored register's value at the cell's width. Reports whether the
// instruction was such a store.
func (x *pathExecutor) globalStore(instr Instruction, state *symbolicState) (handled bool, reason string, ok bool) {
	if !isStoreMnemonic(instr.Mnemonic) || len(instr.Operands) != 2 {
		return false, "", false
	}
	mem, isMem := instr.Operands[1].(Memory)
	if !isMem || mem.Base.Class != ClassX {
		return false, "", false
	}
	base, bound := state.regs[mem.Base.Num]
	if !bound {
		return false, "", false
	}
	name, isGlobal := globalAddrOf(base)
	if !isGlobal {
		return false, "", false
	}
	global, known := x.globals[name]
	if !known {
		return true, "a store through the address of an undeclared global", false
	}
	if global.Aggregate {
		return true, "a store into a top-level record or array (not modeled)", false
	}
	src, isReg := instr.Operands[0].(Register)
	if !isReg || src.Class == ClassV {
		return true, "a vector-register store to a global", false
	}
	if mem.Index != nil || mem.Mode != MemOffset || mem.Offset != 0 {
		return true, "a store through a global's address away from its cell", false
	}
	if size := memorySize(instr.Mnemonic, src.Class); int(size)*8 != global.Bits {
		return true, fmt.Sprintf("a %d-byte store to the %d-bit global %s", size, global.Bits, name), false
	}
	value, okValue := state.read(src)
	if !okValue {
		return true, "unbound register read", false
	}
	if state.globals == nil {
		state.globals = map[string]*term{}
	}
	state.globals[name] = truncate(value, cellWidth(global))
	return true, "", true
}

// unitResult is the result of a path through a function with no result:
// only the package state it writes is compared.
var unitResult = &term{kind: termConst, width: 64}

// registerFrameMemory reports a load or store whose base register holds a
// frame address term, with the address.
func registerFrameMemory(instr Instruction, state *symbolicState) (Memory, int64, bool) {
	// A pair load through a frame address (the result area's parked
	// register, a record copied by pairs) is frame memory as a pair store
	// is (docs/spec/94-assembler.md §9 "The SHA-256 path").
	if len(instr.Operands) == 0 || !(isStoreMnemonic(instr.Mnemonic) || isPlainLoad(instr.Mnemonic) || isSignExtendingLoad(instr.Mnemonic) || instr.Mnemonic == "ldp") {
		return Memory{}, 0, false
	}
	mem, isMem := instr.Operands[len(instr.Operands)-1].(Memory)
	if !isMem || mem.Base.Class != ClassX {
		return Memory{}, 0, false
	}
	base, bound := state.regs[mem.Base.Num]
	if !bound {
		return Memory{}, 0, false
	}
	addr, isFrame := frameAddressOf(base)
	return mem, addr, isFrame
}

// isFrameMemory reports a memory instruction through sp.
func isFrameMemory(instr Instruction) bool {
	if len(instr.Operands) == 0 {
		return false
	}
	mem, isMem := instr.Operands[len(instr.Operands)-1].(Memory)
	return isMem && mem.Base.Class == ClassSP
}

// run executes from item index pc to a ret on every path.
// run executes from item index pc to a ret on every path: the result term
// and the effects (the package-global cells and the span memories
// written), merged across the paths.
func (x *pathExecutor) run(pc int, state *symbolicState) (*term, *pathEffects, string, bool) {
	x.paths++
	if x.paths > x.pathLimit() {
		return nil, nil, "more paths than the verifier's budget (a loop whose trip count depends on the inputs, or too many forks)", false
	}
	arrivedByBranch := false
	for ; pc < len(x.items); pc++ {
		if shape, isEntry := x.loopEntries[pc]; isEntry && !arrivedByBranch && x.guaranteedTailEntry(shape, state) {
			exit, isInstruction := x.items[shape.exit].(Instruction)
			if isInstruction {
				return x.loopEvent(shape, exit, state, true)
			}
		}
		arrivedByBranch = false
		if n := len(x.stops); n > 0 && pc == x.stops[n-1] {
			// The join the enclosing fork collects: this path parks here.
			x.joined = append(x.joined, state)
			return nil, nil, "", true
		}
		instr, isInstr := x.items[pc].(Instruction)
		if !isInstr {
			continue // a label is a position
		}
		x.steps++
		if x.steps > stepBudget || (x.concrete && x.steps > witnessStepBudget) {
			return nil, nil, "more instructions than the verifier's unrolling budget (a loop whose trip count depends on the inputs)", false
		}
		if systemEffectMnemonics[instr.Mnemonic] && x.arch != ArchRV64 {
			// A system instruction: one uninterpreted event of the path,
			// in order (asm/system_effects.go). An exception return ends
			// the path as a return does, with no result.
			ended, reason, ok := x.systemEffect(instr, state)
			if !ok {
				return nil, nil, atInstruction(reason, instr), false
			}
			if ended {
				return x.end(unitResult, state)
			}
			continue
		}
		switch instr.Mnemonic {
		case "ret":
			if x.checkTailFrame && !tailFrameRestored(state) {
				return nil, nil, "caller frame or saved register not restored", false
			}
			if !x.hasResult {
				return x.end(unitResult, state)
			}
			if x.resultClass == ClassV && (x.arch != ArchRV64 || x.floatResult == 0) {
				// A vector result: v0 on AArch64, v8 on RV64 (the RVV psABI);
				// an AArch64 float result is the low lane of v0.
				vreg := 0
				if x.arch == ArchRV64 {
					vreg = rv64VectorResultRegister
				}
				value, ok := state.readVec(vreg)
				if !ok {
					return nil, nil, "result register never written", false
				}
				if x.floatResult != 0 {
					return x.end(value.lanesAt(x.floatResult)[0], state)
				}
				return x.end(value.halves()[x.resultHalf], state)
			}
			if x.resultArea != nil {
				// The chunk of the result area the caller reads: each leaf in
				// it from the slot the body stored, at its offset and width.
				chunks, reason, okArea := x.resultAreaChunks(state)
				if !okArea {
					return nil, nil, atInstruction(reason, instr), false
				}
				return x.endWords(chunks, state)
			}
			result, ok := state.read(x.resultReg)
			if !ok {
				return nil, nil, "result register never written", false
			}
			if x.arch == ArchRV64 {
				// a0 holds the widened result; the contract width reads it.
				// An f32/f64 result is fa0 at its width (LP64D).
				if x.floatResult != 0 {
					result = truncate(result, x.floatResult)
				} else {
					result = truncate(result, widthOf(x.resultClass))
				}
			}
			return x.end(result, state)
		case "brk", "ebreak":
			// A trap: this path delivers no result. The Oak body traps on
			// the same inputs (a failed bounds check, division by zero, an
			// overflowing shift, a failed assert), so the path is outside
			// the equivalence: it drops from the fork it came from, and
			// the condition that reached it leaves the input domain
			// (pathEffects.trap).
			x.ends = append(x.ends, pathEnd{result: trapPath, cond: state.pathCondition(), path: state.path, order: state.orderLog, ordered: true})
			return nil, nil, "", true
		case "bl":
			x.callAt = pc
			if reason, ok := x.noteControl(); !ok {
				return nil, nil, reason, false
			}
			if reason, ok := x.summarizeCall(instr, state); !ok {
				return nil, nil, atInstruction(reason, instr), false
			}
			continue
		case "adrl":
			// A constant table's address: the base of the span its Oak
			// name denotes (executeBodyChunk).
			dest := instr.Operands[0].(Register)
			sym, isSym := instr.Operands[1].(Symbol)
			if !isSym {
				return nil, nil, "adrl without a symbol", false
			}
			if x.fn == nil {
				return nil, nil, "adrl of a symbol that is not a constant table", false
			}
			if _, known := x.fn.Tables[sym.Name]; !known {
				return nil, nil, "adrl of a symbol that is not a constant table", false
			}
			state.write(dest, paramTerm(spanBaseName(TableName(sym.Name)), 64))
			continue
		case "b", "j":
			name := instr.Operands[0].(Symbol).Name
			target, ok := x.labels[name]
			if !ok {
				if x.tailJumps != nil {
					if reason, ok := x.noteControl(); !ok {
						return nil, nil, reason, false
					}
					x.tailJumps = append(x.tailJumps, tailJump{target: name, state: state})
					return nil, nil, "", true
				}
				return nil, nil, "a branch to an unknown label", false
			}
			pc = target - 1 // backward: a loop, bounded by the budgets
			arrivedByBranch = true
			continue
		case "b.", "cbz", "cbnz", "tbz", "tbnz", "beq", "bne", "blt", "bge", "bltu", "bgeu", "beqz", "bnez", "bgez", "bltz", "blez", "bgtz":
			cond, reason, ok := branchCondition(instr, state)
			if !ok {
				return nil, nil, atInstruction(reason, instr), false
			}
			target, ok := x.labels[instr.Operands[len(instr.Operands)-1].(Symbol).Name]
			if !ok {
				return nil, nil, "a branch to an unknown label", false
			}
			if cond.kind == termConst {
				// Decided: one continuation. A counted loop's backward
				// branch always lands here — on every path, since the
				// counter it compares is constant whatever the inputs did
				// inside the loop; the path and step budgets bound the
				// unfolding of forks inside it. A counted loop whose body
				// holds a loop (its own, or a callee's) is the exception:
				// unrolled, each copy of the body would summarize the inner
				// loop again — sixteen copies of a verifier's inner search
				// against a budget of eight events — so it is summarized
				// as a loop like a data-dependent one, and the Oak side
				// summarizes the same loop (lowerWhile).
				if shape, isLoopExit := x.loopExits[pc]; isLoopExit && cond.value == 0 && !x.concrete && (shape.breaks || x.summarizeCounted(shape, instr, state)) {
					return x.loopEvent(shape, instr, state, false)
				}
				if cond.value != 0 {
					pc = target - 1
					arrivedByBranch = true
				}
				continue
			}
			// The exit branch of a recognized loop with an undecided
			// condition: a data-dependent loop, summarized as a loop event
			// and continued past its exit on fresh loop-carried symbols.
			if shape, isLoopExit := x.loopExits[pc]; isLoopExit {
				return x.loopEvent(shape, instr, state, false)
			}
			if isTrapBlock(x.items, target) {
				// A guard: the taken side traps, an end under the guard's
				// condition (the Oak body traps on the same inputs, which
				// leave the domain); this path continues past it under the
				// bound the guard establishes, no fork recorded.
				x.ends = append(x.ends, pathEnd{result: trapPath, cond: conjoin(state.pathCondition(), truncate(cond, 1)), path: state.path})
				// The path goes on where the guard was not taken: a system
				// effect past it runs only there (asm/system_effects.go).
				if state.trapped == nil {
					state.trapped = truncate(cond, 1)
				} else {
					state.trapped = binaryTerm("or", truncate(state.trapped, 1), truncate(cond, 1))
				}
				state.noteTrapGuard(instr)
				// The trapping side is an end, counted against the guards'
				// own budget (guardBudget), not the paths': the path goes
				// on alone.
				x.guards++
				if x.guards > guardBudget {
					return nil, nil, "more trap guards than the verifier's budget (a loop whose trip count depends on the inputs, or too many guarded stores)", false
				}
				continue
			}
			// Any other undecided branch forks. A forward fork whose paths
			// meet again (its immediate post-dominator, joinPoints) runs
			// each side to the join, merges the states parked there into
			// one — each register, slot, cell, and memory a select on the
			// path condition — and continues once; without a join, or a
			// backward branch (an unrecognized loop unfolding until the
			// budgets stop it), each side runs to its end.
			if reason, ok := x.noteControl(); !ok {
				return nil, nil, reason, false
			}
			fork := &forkMark{pc: pc, cond: cond}
			parent := state.path
			takenState := state.clone()
			takenState.assume(cond, fork, true)
			state.assume(notTerm(cond), fork, false)
			// Each side learns what the branch decided about its register.
			bindZeroTest(instr, takenState, true)
			bindZeroTest(instr, state, false)
			noteBranchBound(instr, takenState, state)
			// The fall-through side runs first at a forward fork: the
			// layout's order, which is the Oak body's (`c ? then | else`
			// lays the then block after the branch and jumps to the else
			// block), so the loops the two sides summarize take their
			// indices in the order the Oak side's do — the coupling pairs
			// the k-th event of each side — and a merged state selects
			// `taken ? … : fall-through` under the branch condition's
			// negation, the Oak body's own condition. A loop body's
			// worklist (runBody) runs the fall-through side first too.
			join, hasJoin := x.joins[pc]
			if !hasJoin || target <= pc || join <= pc {
				if target > pc {
					if _, _, reason, ok := x.run(pc+1, state); !ok {
						return nil, nil, atInstruction(reason, instr), false
					}
					return x.run(target, takenState)
				}
				if _, _, reason, ok := x.run(target, takenState); !ok {
					return nil, nil, atInstruction(reason, instr), false
				}
				return x.run(pc+1, state)
			}
			mark := len(x.joined)
			x.stops = append(x.stops, join)
			_, _, reason, ok = x.run(pc+1, state)
			if ok {
				_, _, reason, ok = x.run(target, takenState)
			}
			x.stops = x.stops[:len(x.stops)-1]
			if !ok {
				return nil, nil, atInstruction(reason, instr), false
			}
			parked := append([]*symbolicState(nil), x.joined[mark:]...)
			x.joined = x.joined[:mark]
			if len(parked) == 0 {
				return nil, nil, "", true // both sides ended before the join
			}
			merged, mergeable := x.mergeStates(parent, parked)
			if !mergeable && x.mergeOverflow {
				return nil, nil, atInstruction("the paths merged at their joins exceed the verifier's term budget", instr), false
			}
			if !mergeable {
				for _, parkedState := range parked {
					if _, _, reason, ok := x.run(join, parkedState); !ok {
						return nil, nil, atInstruction(reason, instr), false
					}
				}
				return nil, nil, "", true
			}
			return x.run(join, merged)
		}
		if x.arch == ArchRV64 {
			if reason, ok := x.stepRV64(instr, state); !ok {
				return nil, nil, atInstruction(reason, instr), false
			}
			continue
		}
		if isFrameMemory(instr) {
			if reason, ok := x.frameAccess(instr, state); !ok {
				return nil, nil, atInstruction(reason, instr), false
			}
			continue
		}
		if mem, base, isFrame := registerFrameMemory(instr, state); isFrame {
			if reason, ok := x.registerFrameAccess(instr, state, mem, base); !ok {
				return nil, nil, atInstruction(reason, instr), false
			}
			continue
		}
		if handled, reason, ok := x.atomicInstruction(instr, state); handled {
			// An exclusive store, an LSE atomic, or clrex through a span
			// element (asm/atomics.go).
			if !ok {
				return nil, nil, atInstruction(reason, instr), false
			}
			continue
		}
		if instr.Mnemonic == "ldp" {
			if reason, ok := x.loadPair(instr, state); !ok {
				return nil, nil, atInstruction(reason, instr), false
			}
			continue
		}
		if isLoad(instr.Mnemonic) {
			if dest, isReg := instr.Operands[0].(Register); isReg && dest.Class == ClassV {
				if reason, ok := x.loadVector(instr, state); !ok {
					return nil, nil, atInstruction(reason, instr), false
				}
				continue
			}
			if reason, ok := x.load(instr, state); !ok {
				return nil, nil, atInstruction(reason, instr), false
			}
			continue
		}
		if handled, reason, ok := x.globalStore(instr, state); handled {
			if !ok {
				return nil, nil, atInstruction(reason, instr), false
			}
			continue
		}
		if handled, reason, ok := x.spanStore(instr, state); handled {
			if !ok {
				return nil, nil, atInstruction(reason, instr), false
			}
			continue
		}
		if hasVectorOperand(instr) {
			if reason, ok := x.stepVector(instr, state); !ok {
				return nil, nil, atInstruction(reason, instr), false
			}
			continue
		}
		if handled, reason, ok := x.bindGlobalAddress(instr, state); handled {
			if !ok {
				return nil, nil, atInstruction(reason, instr), false
			}
			continue
		}
		if reason, ok := step(instr, state); !ok {
			return nil, nil, atInstruction(reason, instr), false
		}
	}
	return nil, nil, "no ret reached", false
}

// atInstruction names the instruction behind a refusal that says nothing
// of where it arose (an unbound register read: which register, which
// line), so the verdict points at the code.
func atInstruction(reason string, instr Instruction) string {
	if reason == "unbound register read" {
		return fmt.Sprintf("unbound register read at line %d (%s)", instr.Line, instr.String())
	}
	return reason
}

// pathEnd is one path's outcome: its result and effects, or trapPath, with
// the path that reached it and, for a trap, the exact condition (the path's
// with the guard's).
type pathEnd struct {
	result  *term
	more    []*term // a record result through memory: its words past the first
	effects *pathEffects
	cond    *term
	path    *pathNode
	// order: the path's accesses of span cells when it ended (ordered set):
	// a return, an exception return, or a trap reached at its own block. A
	// guard's trapping side is no end of its own (the path goes on).
	order   []orderAccess
	ordered bool
}

// end records a path that returned result from state.
func (x *pathExecutor) end(result *term, state *symbolicState) (*term, *pathEffects, string, bool) {
	x.noteSystemTrace(state)
	x.ends = append(x.ends, pathEnd{result: result, effects: state.effects(), path: state.path, order: state.orderLog, ordered: true})
	return nil, nil, "", true
}

// endWords records a path that returned the words of a record result
// through memory: the first is the path's result, the rest ride along.
func (x *pathExecutor) endWords(words []*term, state *symbolicState) (*term, *pathEffects, string, bool) {
	x.noteSystemTrace(state)
	x.ends = append(x.ends, pathEnd{result: words[0], more: words[1:], effects: state.effects(), path: state.path, order: state.orderLog, ordered: true})
	return nil, nil, "", true
}

// word is the end's word k of a record result: the result for the first.
func (e *pathEnd) word(k int) *term {
	if k == 0 {
		return e.result
	}
	return e.more[k-1]
}

// conjoin is the conjunction of two 1-bit conditions, either nil for true.
// A constant decides or drops out, and a condition against its complement
// (`c and not c`) is false: the paths' conditions meet their negations at
// the joins (mergeStates) and in the guards past them, and left standing
// the clutter grows every decision after the join.
func conjoin(a, b *term) *term {
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}
	a, b = truncate(a, 1), truncate(b, 1)
	if a.kind == termConst {
		if a.value&1 == 0 {
			return a
		}
		return b
	}
	if b.kind == termConst {
		if b.value&1 == 0 {
			return b
		}
		return a
	}
	if complementary(a, b) {
		return constTerm(0, 1)
	}
	// Absorption: a conjunct the other side already holds adds nothing
	// (`(c and d) and c`: a path condition conjoined onto a guard that
	// carries it, guardWrites), and the duplicate is what told the two
	// sides' guards apart in the aligned fast path.
	if hasOperand(a, "and", b) {
		return a
	}
	if hasOperand(b, "and", a) {
		return b
	}
	return binaryTerm("and", a, b)
}

// hasOperand reports b among the operands of a's tree of op nodes, to a
// small depth: the same node, or the same term (sameTerm).
func hasOperand(a *term, op string, b *term) bool {
	budget := sameTermBudget
	var walk func(t *term, depth int) bool
	walk = func(t *term, depth int) bool {
		if t == b || sameTerm(t, b, &budget) {
			return true
		}
		if depth == 0 || t.kind != termBinary || t.op != op {
			return false
		}
		return walk(t.left, depth-1) || walk(t.right, depth-1)
	}
	return walk(a, 8)
}

// disjoin is the disjunction of two 1-bit conditions (neither nil), with
// conjoin's folds: a constant decides or drops out, and a condition
// against its complement (`c or not c`, the two sides of a fork meeting at
// their join) is true.
func disjoin(a, b *term) *term {
	a, b = truncate(a, 1), truncate(b, 1)
	if a.kind == termConst {
		if a.value&1 == 1 {
			return a
		}
		return b
	}
	if b.kind == termConst {
		if b.value&1 == 1 {
			return b
		}
		return a
	}
	if complementary(a, b) {
		return constTerm(1, 1)
	}
	if hasOperand(a, "or", b) {
		return a
	}
	if hasOperand(b, "or", a) {
		return b
	}
	return binaryTerm("or", a, b)
}

// runAll executes the body from its first item and folds the paths' ends
// along the tree of forks they took (foldTree): the result and effects at
// a fork select on its condition between the two sides' — as they did
// when every path ran to its end — and the ends past a join stand in for
// both sides wherever a side parked rather than ended. The trap condition
// is the disjunction of the trapping ends' exact conditions. Every path
// trapping is trapPath.
func (x *pathExecutor) runAll(state *symbolicState) (*term, *pathEffects, string, bool) {
	if _, _, reason, ok := x.run(0, state); !ok {
		return nil, nil, reason, false
	}
	chains := make([][]*pathNode, len(x.ends))
	all := make([]int, len(x.ends))
	trap := x.callTraps
	for k, e := range x.ends {
		all[k] = k
		var chain []*pathNode
		for at := e.path; at != nil; at = at.parent {
			chain = append(chain, at)
		}
		for a, b := 0, len(chain)-1; a < b; a, b = a+1, b-1 {
			chain[a], chain[b] = chain[b], chain[a]
		}
		chains[k] = chain
		if e.result == trapPath {
			x.hasNonAbstractTrap = true
			cond := e.cond
			if cond == nil {
				cond = constTerm(1, 1)
			}
			if trap == nil {
				trap = cond
			} else {
				trap = binaryTerm("or", cond, trap)
			}
		}
	}
	result, effects := x.foldTree(all, chains, 0, 0, nil, nil)
	if result == nil {
		return trapPath, &pathEffects{trap: trap}, "", true
	}
	if x.resultChunks > 1 {
		// The other words of a record result through memory, each folded
		// along the same fork tree (a trapping end has no words; the fold
		// skips it as it skips the end's first word).
		x.moreResults = make([]*term, x.resultChunks-1)
		for k := 1; k < x.resultChunks; k++ {
			x.moreResults[k-1], _ = x.foldTree(all, chains, 0, k, nil, nil)
		}
	}
	out := pathEffects{trap: trap}
	if effects != nil {
		out.cells, out.writes = effects.cells, effects.writes
	}
	return result, &out, "", true
}

// foldTree combines the ends whose paths share the first level nodes. At
// this level the paths either end (one returning end at most; trapping
// ends count only in the trap condition), fork — one fork, its sides
// folded in turn — or pass a join node, whose ends are the continuation
// both sides of the fork share: the fallback for a side that parked there
// instead of ending. A side with no value (it trapped, or every path in
// it did) yields the other side's, as the fork did when its paths ran to
// their ends. word picks the word of a record result through memory
// (0 for every other result); the effects fold with the first word only.
func (x *pathExecutor) foldTree(ends []int, chains [][]*pathNode, level int, word int, fallback *term, fallbackEffects *pathEffects) (*term, *pathEffects) {
	var here *pathEnd
	var fork *forkMark
	var trueEnds, falseEnds, joinEnds []int
	for _, k := range ends {
		chain := chains[k]
		if len(chain) <= level {
			if x.ends[k].result != trapPath {
				e := x.ends[k]
				here = &e
			}
			continue
		}
		node := chain[level]
		switch {
		case node.fork == nil:
			joinEnds = append(joinEnds, k)
		case node.side:
			fork = node.fork
			trueEnds = append(trueEnds, k)
		default:
			fork = node.fork
			falseEnds = append(falseEnds, k)
		}
	}
	if here != nil {
		return here.word(word), here.effects
	}
	if len(joinEnds) > 0 {
		fallback, fallbackEffects = x.foldTree(joinEnds, chains, level+1, word, fallback, fallbackEffects)
	}
	if fork == nil {
		return fallback, fallbackEffects
	}
	taken, takenEffects := x.foldTree(trueEnds, chains, level+1, word, fallback, fallbackEffects)
	fallThrough, fallEffects := x.foldTree(falseEnds, chains, level+1, word, fallback, fallbackEffects)
	switch {
	case taken == nil:
		return fallThrough, fallEffects
	case fallThrough == nil:
		return taken, takenEffects
	}
	if word > 0 {
		return iteTerm(fork.cond, taken, fallThrough), nil
	}
	return iteTerm(fork.cond, taken, fallThrough), x.mergeEffects(fork.cond, takenEffects, fallEffects)
}

// mergeStates merges the states parked at a join into one continuation:
// the last parked stands, and each earlier one selects over it on its
// own (exact) path condition; the merged path is a join node under the
// fork's parent holding the disjunction of the merged paths' conditions
// relative to it. Reports false when two states cannot merge (the
// frames' depths differ).
func (x *pathExecutor) mergeStates(parent *pathNode, parked []*symbolicState) (*symbolicState, bool) {
	if len(parked) == 1 {
		return parked[0], true
	}
	acc := parked[len(parked)-1]
	rel := acc.path.conditionBelow(parent)
	for i := len(parked) - 2; i >= 0; i-- {
		s := parked[i]
		cond := s.pathCondition()
		if cond == nil {
			cond = constTerm(1, 1)
		}
		merged, ok := x.mergeTwo(cond, s, acc)
		if !ok {
			return nil, false
		}
		acc = merged
		if below := s.path.conditionBelow(parent); below != nil && rel != nil {
			rel = disjoin(below, rel)
		} else {
			rel = nil
		}
	}
	if rel == nil {
		rel = constTerm(1, 1)
	}
	acc.path = &pathNode{parent: parent, cond: rel}
	// The merged state's size (mergedTermBudget): every register, slot,
	// cell and write, as distinct nodes.
	var held []*term
	for _, t := range acc.regs {
		held = append(held, t)
	}
	for _, slot := range acc.frame {
		held = append(held, slot.value)
	}
	for _, t := range acc.globals {
		held = append(held, t)
	}
	for _, log := range acc.writes {
		for _, w := range log {
			held = append(held, w.index, w.value, w.guard)
		}
	}
	if _, exceeded := dagNodes(mergedTermBudget, held...); exceeded {
		x.mergeOverflow = true
		return nil, false
	}
	return acc, true
}

// mergeTwo merges two states: a under cond, b otherwise. What only one
// side holds — a register, a slot, a vector — is unbound after the merge
// (a read of it on the other path would have been unbound too); what both
// hold selects on cond; the flags are forgotten; the cells and memories
// merge as a fork's effects do; a bound survives when both sides hold it.
func (x *pathExecutor) mergeTwo(cond *term, a, b *symbolicState) (*symbolicState, bool) {
	if a.disp != b.disp || a.arch != b.arch {
		return nil, false
	}
	cond = truncate(cond, 1)
	sel := func(l, r *term) *term {
		if l == r || equalTerms(l, r) {
			return l
		}
		return iteTerm(cond, l, r)
	}
	frame, ok := mergeFrameSlots(a.frame, b.frame, sel)
	if !ok {
		return nil, false
	}
	out := &symbolicState{arch: a.arch, disp: a.disp, notes: a.notes, regs: map[int]*term{}, frame: frame}
	// At a join, a register's original entry value is available only if
	// every incoming path preserved it. The union also survives later
	// actual writes, which must not reinstate entry provenance.
	if len(a.invalidEntryGPR) != 0 || len(b.invalidEntryGPR) != 0 {
		out.invalidEntryGPR = make(map[int]bool, len(a.invalidEntryGPR)+len(b.invalidEntryGPR))
		for reg := range a.invalidEntryGPR {
			out.invalidEntryGPR[reg] = true
		}
		for reg := range b.invalidEntryGPR {
			out.invalidEntryGPR[reg] = true
		}
	}
	for reg, l := range a.regs {
		if r, has := b.regs[reg]; has {
			out.regs[reg] = sel(l, r)
		}
	}
	if a.vregs != nil && b.vregs != nil {
		out.vregs = map[int]vecValue{}
		for reg, l := range a.vregs {
			r, has := b.vregs[reg]
			if !has || r.bits != l.bits || len(r.lanes) != len(l.lanes) {
				continue
			}
			lanes := make([]*term, len(l.lanes))
			for k := range lanes {
				lanes[k] = sel(l.lanes[k], r.lanes[k])
			}
			out.vregs[reg] = vecValue{bits: l.bits, lanes: lanes}
		}
	}
	if a.fregs != nil && b.fregs != nil {
		out.fregs = map[int]*term{}
		for reg, l := range a.fregs {
			if r, has := b.fregs[reg]; has {
				out.fregs[reg] = sel(l, r)
			}
		}
	}
	if a.rvcfg != nil && b.rvcfg != nil && *a.rvcfg == *b.rvcfg {
		cfg := *a.rvcfg
		out.rvcfg = &cfg
	}
	out.globals = x.mergeCells(cond, a.globals, b.globals)
	out.writes = mergeWrites(cond, a.writes, b.writes)
	// A merged path's accesses are no longer one path's: the ordering is
	// then decided by span alone (asm/ordering.go).
	x.orderMerged = true
	// No system effect follows a fork (pathExecutor.noteControl), so the
	// merged path's trap condition is kept only for completeness.
	switch {
	case a.trapped != nil && b.trapped != nil:
		out.trapped = binaryTerm("or", truncate(a.trapped, 1), truncate(b.trapped, 1))
	case a.trapped != nil:
		out.trapped = a.trapped
	default:
		out.trapped = b.trapped
	}
	switch {
	case a.unknownFrom != nil && b.unknownFrom != nil:
		from := *a.unknownFrom
		if *b.unknownFrom < from {
			from = *b.unknownFrom
		}
		out.unknownFrom = &from
	case a.unknownFrom != nil:
		from := *a.unknownFrom
		out.unknownFrom = &from
	case b.unknownFrom != nil:
		from := *b.unknownFrom
		out.unknownFrom = &from
	}
	if len(a.bounds) > 0 && len(b.bounds) > 0 {
		out.bounds = map[int]uint64{}
		for reg, l := range a.bounds {
			if r, has := b.bounds[reg]; has && r == l {
				out.bounds[reg] = l
			}
		}
	}
	if len(a.termBounds) > 0 && len(b.termBounds) > 0 {
		out.termBounds = map[*term]uint64{}
		for t, l := range a.termBounds {
			if r, has := b.termBounds[t]; has && r == l {
				out.termBounds[t] = l
			}
		}
	}
	return out, true
}

// joinPoints maps each conditional branch to its immediate post-dominator
// among the items — the point every path from the branch passes on its
// way to a return or trap — when it has one other than the exit itself.
// Post-dominators by the iterative set equations over the items' control
// flow (a label falls through, a jump goes to its label, a conditional
// branch both ways, ret and brk leave).
func joinPoints(items []Item, labels map[string]int) map[int]int {
	n := len(items)
	if n == 0 {
		return nil
	}
	exit := n
	succ := make([][]int, n)
	for i, item := range items {
		instr, isInstr := item.(Instruction)
		next := i + 1
		if next >= n {
			next = exit
		}
		switch {
		case !isInstr:
			succ[i] = []int{next}
		case instr.Mnemonic == "ret" || instr.Mnemonic == "brk" || instr.Mnemonic == "ebreak":
			succ[i] = []int{exit}
		case isUnconditionalJump(instr.Mnemonic):
			if sym, isSym := instr.Operands[0].(Symbol); isSym {
				if target, known := labels[sym.Name]; known {
					succ[i] = []int{target}
					continue
				}
			}
			succ[i] = []int{exit}
		case isConditionalBranch(instr.Mnemonic) && len(instr.Operands) > 0:
			if isGuardBranch(items, labels, instr) {
				// A guard's trap path yields nothing: the meeting points
				// are those of the paths that yield.
				succ[i] = []int{next}
				continue
			}
			if sym, isSym := instr.Operands[len(instr.Operands)-1].(Symbol); isSym {
				if target, known := labels[sym.Name]; known {
					succ[i] = []int{target, next}
					continue
				}
			}
			succ[i] = []int{next}
		default:
			succ[i] = []int{next}
		}
	}
	words := (n + 1 + 63) / 64
	full := make([]uint64, words)
	for i := 0; i <= n; i++ {
		full[i/64] |= 1 << uint(i%64)
	}
	pdom := make([][]uint64, n+1)
	for i := 0; i < n; i++ {
		pdom[i] = append([]uint64(nil), full...)
	}
	pdom[exit] = make([]uint64, words)
	pdom[exit][exit/64] |= 1 << uint(exit%64)
	for changed := true; changed; {
		changed = false
		for i := n - 1; i >= 0; i-- {
			set := append([]uint64(nil), full...)
			for _, s := range succ[i] {
				for w := range set {
					set[w] &= pdom[s][w]
				}
			}
			set[i/64] |= 1 << uint(i%64)
			for w := range set {
				if set[w] != pdom[i][w] {
					pdom[i] = set
					changed = true
					break
				}
			}
		}
	}
	size := func(set []uint64) int {
		count := 0
		for _, w := range set {
			count += bits.OnesCount64(w)
		}
		return count
	}
	has := func(set []uint64, i int) bool { return set[i/64]&(1<<uint(i%64)) != 0 }
	joins := map[int]int{}
	for i := 0; i < n; i++ {
		instr, isInstr := items[i].(Instruction)
		if !isInstr || !isConditionalBranch(instr.Mnemonic) {
			continue
		}
		best, bestSize := -1, -1
		for d := 0; d < n; d++ {
			if d == i || !has(pdom[i], d) {
				continue
			}
			if sz := size(pdom[d]); sz > bestSize {
				best, bestSize = d, sz
			}
		}
		if best >= 0 {
			joins[i] = best
		}
	}
	return joins
}

// load executes `ldr rD, [xB, #off]` through a span base: the seam checker
// has already placed the access under a dominating length guard, so the
// verifier's only question is which element it reads. The offset must be a
// whole element and the register width the element's width; loads from the
// frame, stores, and moving bases are outside the subset.
// loadPair reads `ldp xA, xB, [xE, #off]` off a span element address
// (nativegen/pair_loads.go) as two loads of the register width, the
// second one width on; the frame's pairs are read before this.
func (x *pathExecutor) loadPair(instr Instruction, state *symbolicState) (string, bool) {
	if len(instr.Operands) != 3 {
		return "a pair load in a form the verifier does not read", false
	}
	first, okA := instr.Operands[0].(Register)
	second, okB := instr.Operands[1].(Register)
	mem, okM := instr.Operands[2].(Memory)
	if !okA || !okB || !okM || first.Class == ClassV || mem.Mode != MemOffset {
		return "a pair load the verifier does not read (a vector pair, or a pre/post-indexed form outside the frame)", false
	}
	if reason, ok := x.load(Instruction{Mnemonic: "ldr", Operands: []Operand{first, mem}, Line: instr.Line}, state); !ok {
		return reason, false
	}
	next := mem
	next.Offset += int64(widthOf(first.Class) / 8)
	return x.load(Instruction{Mnemonic: "ldr", Operands: []Operand{second, next}, Line: instr.Line}, state)
}

func (x *pathExecutor) load(instr Instruction, state *symbolicState) (string, bool) {
	// The instruction whose ordering form the span read takes (asm/ordering.go).
	x.accessMnemonic = instr.Mnemonic
	defer func() { x.accessMnemonic = "" }()
	dest, isReg := instr.Operands[0].(Register)
	if !isReg || dest.Class == ClassV {
		return "a vector-register load", false
	}
	mem := instr.Operands[1].(Memory)
	if mem.Base.Class == ClassSP {
		return "frame memory", false
	}
	base, bound := state.regs[mem.Base.Num]
	if !bound {
		return "a load through a register that is not a span base", false
	}
	if name, isGlobal := globalAddrOf(base); isGlobal {
		x.cellRead = true
		// The global's cell: its value on entry, a parameter of the proof
		// (a store to it leaves the body trusted, so the value never
		// changes along a verified path).
		global, known := x.globals[name]
		if !known {
			return "a load through the address of an undeclared global", false
		}
		if global.Aggregate {
			return "a load from a top-level record or array (not modeled)", false
		}
		if mem.Index != nil || mem.Mode != MemOffset || mem.Offset != 0 {
			return "a load through a global's address away from its cell", false
		}
		size := memorySize(instr.Mnemonic, dest.Class)
		if int(size)*8 != global.Bits {
			return fmt.Sprintf("a %d-byte load of the %d-bit global %s", size, global.Bits, name), false
		}
		// The cell's current value on this path: what a store on the path
		// put there, else the entry parameter.
		value, written := state.globals[name]
		if !written {
			value = cellEntry(name, global)
		}
		if isSignExtendingLoad(instr.Mnemonic) && cellWidth(global) == global.Bits {
			state.write(dest, extendTerm(value, global.Bits, widthOf(dest.Class), true))
		} else {
			state.write(dest, zeroExtend(value, widthOf(dest.Class)))
		}
		return "", true
	}
	if handled, reason, ok := x.recordSpanLoad(instr, dest, mem, base, state); handled {
		return reason, ok
	}
	param, baseOffset, isSpan := spanBaseOf(base)
	if !isSpan {
		// A span element's address in the base (an atomic cell reached by
		// storage path): the element is the index term's.
		name, offset, index, shift, isElement := elementBaseOf(base)
		if !isElement || mem.Mode != MemOffset {
			return "a load through a register that is not a span base", false
		}
		elem, known := x.spans[name]
		if derived, at, isDerived := spanAddressOf(base, elem); isDerived && known && elem > 0 {
			// A derived span's base (`subslice`), possibly re-sliced, with
			// or without a scaled index in the addressing mode: the root's
			// element at the indices' sum (asm/derived_spans.go).
			name, index, offset, shift = derived, at, 0, log2(elem)
			if mem.Index != nil {
				if int64(1)<<uint(mem.Shift) != elem {
					return "an indexed load whose scale is not the element size", false
				}
				further, ok := state.read(*mem.Index)
				if !ok {
					return "unbound register read", false
				}
				index = addIndex(index, truncate(further, 32))
			}
			if index == nil {
				index = constTerm(0, 32)
			}
		} else if mem.Index != nil {
			return "a load through a register that is not a span base", false
		}
		if !known || elem == 0 || int64(1)<<uint(shift) != elem || offset%elem != 0 || mem.Offset%elem != 0 {
			return "a load through an element address not aligned to an element", false
		}
		size := memorySize(instr.Mnemonic, dest.Class)
		if size != elem {
			return fmt.Sprintf("a %d-byte load over %d-byte elements", size, elem), false
		}
		at := truncate(index, 32)
		if extra := offset/elem + mem.Offset/elem; extra != 0 {
			at = binaryTerm("add", at, constTerm(uint64(extra), 32))
		}
		value := x.elementIn(state, name, at, int(elem)*8)
		if isSignExtendingLoad(instr.Mnemonic) {
			state.write(dest, extendTerm(value, int(elem)*8, widthOf(dest.Class), true))
		} else {
			state.write(dest, zeroExtend(value, widthOf(dest.Class)))
		}
		return "", true
	}
	if record, isRecord := x.records[param]; isRecord {
		// The caller's copy of a record argument: a load at a leaf's exact
		// offset and width is that leaf.
		size := memorySize(instr.Mnemonic, dest.Class)
		var value *term
		if mem.Index != nil {
			// At a register index under the checker's guard (`cmp wI, #K;
			// b.hs trap`, state.bounds): the element of the array field
			// the address starts, selected from the field's leaves by the
			// index — the fold the Oak side builds for `a.at[i]`
			// (elementUnderIndexTerm), last leaf first.
			arg := newRecordSpanArg(record.size, record.leaves)
			prefix, length, stride, isArray := arg.arrayFieldAt(baseOffset + mem.Offset)
			if !isArray {
				return "an indexed load through a record argument at an offset that starts no array field", false
			}
			if int64(1)<<uint(mem.Shift) != stride || size != stride {
				return fmt.Sprintf("an indexed load through a record argument (%s) whose scale is not the element size", prefix), false
			}
			idx, okIndex := state.read(*mem.Index)
			if !okIndex {
				return "unbound register read", false
			}
			index := truncate(idx, 32)
			first, last := int64(0), length-1
			if index.kind == termConst {
				// A decided guard (including one in an unrolled counted
				// loop) records no symbolic bound. The constant itself
				// selects one leaf, still within this array field.
				if index.value >= uint64(length) {
					return "an indexed load through a record argument past the array field", false
				}
				first, last = int64(index.value), int64(index.value)
			} else {
				bound, isBounded := state.bounds[mem.Index.Num]
				if !isBounded || bound > uint64(length) {
					return "an indexed load through a record argument without a dominating constant index guard", false
				}
			}
			if memory, isMemory := x.recordArrayMemory(record.leaves, prefix, baseOffset+mem.Offset, stride, length, size); isMemory && index.kind != termConst {
				// A large array field read at a symbolic index is a read
				// of the memory its leaves are the elements of — the Oak
				// side's rule for the same array (elementUnderIndexTerm),
				// a store into a record argument being refused, so the
				// leaves are the parameters throughout.
				value = selectTerm(memory, index, int(size)*8)
			} else {
				for k := last; k >= first; k-- {
					leaf, okLeaf := x.recordBytes(record.leaves, baseOffset+mem.Offset+k*stride, size)
					if !okLeaf {
						return "an indexed load through a record argument cutting through a field", false
					}
					if value == nil {
						value = leaf
					} else {
						value = iteTerm(truncate(cmpTerm("eq", index, constTerm(uint64(k), 32)), 1), leaf, value)
					}
				}
			}
		} else {
			var ok bool
			value, ok = x.recordBytes(record.leaves, baseOffset+mem.Offset, size)
			if !ok {
				return "a load from a record argument cutting through a field", false
			}
		}
		if isSignExtendingLoad(instr.Mnemonic) {
			state.write(dest, extendTerm(value, int(size)*8, widthOf(dest.Class), true))
		} else {
			state.write(dest, zeroExtend(value, widthOf(dest.Class)))
		}
		return "", true
	}
	elem := x.spans[param]
	if mem.Mode != MemOffset {
		return "a span base moved by pre/post-index", false
	}
	if elem == 0 || baseOffset%elem != 0 {
		return "a derived span base not aligned to an element", false
	}
	baseIndex := baseOffset / elem
	// The access size is the element size; a narrower load extends the
	// element into its register — zero-extending, or sign-extending for
	// the ldrs* family.
	size := memorySize(instr.Mnemonic, dest.Class)
	if size < elem || size%elem != 0 || isSignExtendingLoad(instr.Mnemonic) && size != elem {
		return fmt.Sprintf("a %d-byte load over %d-byte elements", size, elem), false
	}
	extend := func(element *term) *term {
		if isSignExtendingLoad(instr.Mnemonic) {
			return extendTerm(element, int(elem)*8, widthOf(dest.Class), true)
		}
		return zeroExtend(element, widthOf(dest.Class))
	}
	// A load wider than the element (`ldr x` over bytes, the little-endian
	// word assembly the native backend fuses, docs/spec/94-assembler.md §9)
	// reads size/elem consecutive elements: the value is the or of each
	// element shifted to its byte position — the term Oak's `u64(v[i]) |
	// u64(v[i+1]) << 8 | …` spells (Oak.Assembler.wide_load_assembles).
	wide := func(first *term) *term {
		if size == elem {
			return extend(x.elementIn(state, param, first, int(elem)*8))
		}
		var value *term
		for k := int64(0); k < size/elem; k++ {
			at := first
			if k != 0 {
				at = binaryTerm("add", truncate(first, 32), constTerm(uint64(k), 32))
			}
			element := zeroExtend(x.elementIn(state, param, at, int(elem)*8), widthOf(dest.Class))
			if k != 0 {
				element = binaryTerm("shl", element, constTerm(uint64(k*elem*8), widthOf(dest.Class)))
			}
			if value == nil {
				value = element
			} else {
				value = binaryTerm("or", value, element)
			}
		}
		return value
	}
	if mem.Index != nil {
		// [base, wI, uxtw #s]: element wI. Along an unrolled counted loop the
		// index register is a constant on every iteration; a data-dependent
		// index names no single element.
		if int64(1)<<uint(mem.Shift) != elem {
			return "an indexed load whose scale is not the element size", false
		}
		index, ok := state.read(*mem.Index)
		if !ok {
			return "unbound register read", false
		}
		if baseIndex != 0 {
			index = binaryTerm("add", truncate(index, 32), constTerm(uint64(baseIndex), 32))
		}
		state.write(dest, wide(truncate(index, 32)))
		return "", true
	}
	if mem.Offset < 0 || mem.Offset%elem != 0 {
		return "a load not aligned to an element", false
	}
	state.write(dest, wide(constTerm(uint64(mem.Offset/elem+baseIndex), 32)))
	return "", true
}

// leafInput is a leaf parameter's term: its witness value in a concrete
// run, else the parameter.
func (x *pathExecutor) leafInput(name string, width int) *term {
	if x.env != nil {
		if concrete, isConcrete := x.env[name]; isConcrete {
			return constTerm(concrete&mask(width), width)
		}
	}
	return paramTerm(name, width)
}

// recordBytes assembles size bytes at offset of a by-reference record
// argument from the leaves inside the range (padding zero); a leaf the
// range cuts through is outside the subset.
func (x *pathExecutor) recordBytes(leaves []compositeLeaf, offset, size int64) (*term, bool) {
	var value *term
	for _, leaf := range leaves {
		// A leaf narrower than a byte (a Bool) still occupies its byte:
		// rounding its width down to zero bytes would drop a Bool at the
		// start of the window and read the field as zero.
		end := leaf.offset + (int64(leaf.width)+7)/8
		if end <= offset || leaf.offset >= offset+size {
			continue
		}
		t := leaf.guarded(x.leafInput(leaf.name, leaf.width), func(name string) *term { return x.leafInput(name, 32) })
		var placed *term
		switch {
		case leaf.offset >= offset && end <= offset+size:
			placed = zeroExtend(t, int(size)*8)
			if shift := (leaf.offset - offset) * 8; shift > 0 {
				placed = binaryTerm("shl", placed, constTerm(uint64(shift), int(size)*8))
			}
		case leaf.offset <= offset && end >= offset+size && leaf.width%8 == 0:
			// The range is inside the leaf: its bytes there. A union's
			// narrow payload is read where a wider one of another variant
			// stands.
			if shift := (offset - leaf.offset) * 8; shift > 0 {
				t = binaryTerm("shr", t, constTerm(uint64(shift), leaf.width))
			}
			placed = truncate(t, int(size)*8)
		default:
			return nil, false
		}
		if value == nil {
			value = placed
		} else {
			value = binaryTerm("or", value, placed)
		}
	}
	if value == nil {
		value = constTerm(0, int(size)*8)
	}
	return value, true
}

// spanBaseOf reads a term as a span base: the parameter `&v`, or `&v` plus a
// constant byte offset (a subslice with a constant start).
func spanBaseOf(t *term) (param string, offset int64, ok bool) {
	switch t.kind {
	case termParam:
		if strings.HasPrefix(t.name, "&") {
			return strings.TrimPrefix(t.name, "&"), 0, true
		}
	case termBinary:
		if t.op != "add" {
			return "", 0, false
		}
		if name, base, isSpan := spanBaseOf(t.left); isSpan && t.right.kind == termConst {
			return name, base + int64(t.right.value), true
		}
		if name, base, isSpan := spanBaseOf(t.right); isSpan && t.left.kind == termConst {
			return name, base + int64(t.left.value), true
		}
	}
	return "", 0, false
}

// isLoad reports the load mnemonics the executor resolves through a span:
// the plain loads, and the acquire and exclusive loads of the atomics,
// whose value is the element's (their ordering is the checker's concern,
// not the term's; docs/spec/65-machine-memory.md section 7).
func isLoad(mnemonic string) bool {
	switch mnemonic {
	case "ldar", "ldarb", "ldarh", "ldxr", "ldxrb", "ldxrh", "ldaxr", "ldaxrb", "ldaxrh", "ldapr", "ldaprb", "ldaprh":
		// ldapr: the RCpc acquire load (Armv8.3, what clang emits for an
		// acquire load on the Apple cores and other LRCPC targets).
		return true
	}
	return isPlainLoad(mnemonic)
}

// elementBaseOf reads a register holding a span element's address —
// `add xE, xB, wI, uxtw #s` steps to add(base, shl(zext(wI), s)) — as the
// span, the constant part of the base offset, the element index term, and
// the shift; the native backend addresses an atomic cell this way.
func elementBaseOf(t *term) (param string, baseOffset int64, index *term, shift int, ok bool) {
	if t.kind != termBinary || t.op != "add" {
		return "", 0, nil, 0, false
	}
	for _, sides := range [][2]*term{{t.left, t.right}, {t.right, t.left}} {
		name, base, isSpan := spanBaseOf(sides[0])
		if !isSpan {
			continue
		}
		scaled := sides[1]
		if scaled.kind == termBinary && scaled.op == "shl" && scaled.right.kind == termConst {
			return name, base, scaled.left, int(scaled.right.value), true
		}
		return name, base, scaled, 0, true
	}
	return "", 0, nil, 0, false
}

// element is the span element at an index term; in a concrete run the
// witness memory's value.
func (x *pathExecutor) element(span string, index *term, width int) *term {
	if x.zeroSpans[span] {
		return constTerm(0, width) // a zero-filled owned array's entry contents
	}
	if x.concrete && index.kind == termConst {
		return constTerm(witnessElement(x.env, span, index.value&mask(32), width), width)
	}
	return selectTerm(span, index, width)
}

// bindGlobalAddress executes `add xA, xN, :lo12:G` for a top-level array
// G the executor reads as a span (globalArrayShape): xA is the span base
// `&G`, which the loads and stores through it read as a span parameter's
// (step binds every other global's address to `&global:G`).
func (x *pathExecutor) bindGlobalAddress(instr Instruction, state *symbolicState) (handled bool, reason string, ok bool) {
	if instr.Mnemonic != "add" || len(instr.Operands) != 3 {
		return false, "", false
	}
	sym, isSym := instr.Operands[2].(Symbol)
	if !isSym || !sym.Lo12 {
		return false, "", false
	}
	global, known := x.globals[sym.Name]
	if !known {
		return false, "", false
	}
	if _, _, _, isArray := globalArrayShape(global); !isArray {
		return false, "", false
	}
	if _, isSpan := x.spans[sym.Name]; !isSpan {
		return false, "", false
	}
	dest := instr.Operands[0].(Register)
	base, bound := operandTerm(state, instr.Operands[1], 64)
	if !bound || base.kind != termParam || base.name != globalPageName(sym.Name) {
		return true, "add :lo12: over a register that does not hold the symbol's page", false
	}
	state.write(dest, paramTerm(spanBaseName(sym.Name), 64))
	return true, "", true
}

// step executes one data-processing instruction on the state.
func step(instr Instruction, state *symbolicState) (string, bool) {
	if instr.Mnemonic == "add" && len(instr.Operands) == 3 {
		if sym, isSym := instr.Operands[2].(Symbol); isSym && sym.Lo12 {
			// `add xA, xN, :lo12:G` over G's page: xA is G's address.
			dest := instr.Operands[0].(Register)
			base, ok := operandTerm(state, instr.Operands[1], 64)
			if !ok || base.kind != termParam || base.name != globalPageName(sym.Name) {
				return "add :lo12: over a register that does not hold the symbol's page", false
			}
			state.write(dest, paramTerm(globalAddrName(sym.Name), 64))
			return "", true
		}
	}
	for _, reg := range registerOperands(instr.Operands) {
		if reg.Class == ClassV {
			return "a floating-point or vector instruction (" + instr.Mnemonic + ")", false
		}
	}
	{
		switch instr.Mnemonic {
		case "mov", "movz":
			dest := instr.Operands[0].(Register)
			value, ok := operandTerm(state, instr.Operands[1], widthOf(dest.Class))
			if !ok {
				return "unbound register read", false
			}
			state.write(dest, value)
		case "movk":
			// Insert a halfword: the destination's other bits are kept.
			dest := instr.Operands[0].(Register)
			width := widthOf(dest.Class)
			imm, isImm := instr.Operands[1].(Immediate)
			if !isImm {
				return "movk without an immediate", false
			}
			old, ok := state.read(dest)
			if !ok {
				return "unbound register read", false
			}
			keep := ^(uint64(0xffff) << uint(imm.Shift)) & mask(width)
			kept := binaryTerm("and", old, constTerm(keep, width))
			state.write(dest, binaryTerm("or", kept, constTerm(uint64(imm.Value)<<uint(imm.Shift), width)))
		case "cmp":
			left := instr.Operands[0].(Register)
			width := widthOf(left.Class)
			l, okL := operandTerm(state, left, width)
			r, okR := operandTerm(state, instr.Operands[1], width)
			if !okL || !okR {
				return "unbound register read", false
			}
			state.flags = &flagsFact{left: l, right: r, width: width, indexReg: -1}
			// `cmp wI, #K` bounds an index; `cmp xN, #K` bounds a 64-bit
			// shift count (the backend's guard before `lsl xD, xS, xN`,
			// docs/spec/94-assembler.md §8, variable shift counts). The
			// bound is kept by register number: below K in xN, the low
			// half wN is below K too.
			if imm, isImm := instr.Operands[1].(Immediate); isImm && (left.Class == ClassW || left.Class == ClassX) && imm.Shift == 0 {
				state.flags.indexReg, state.flags.bound = left.Num, uint64(imm.Value)
			}
		case "csel", "cset":
			// The select reads the flags as the comparison that produced them.
			if state.flags == nil || state.flags.unknown {
				return fmt.Sprintf("%s reading flags not produced by cmp/subs", instr.Mnemonic), false
			}
			code := instr.Operands[len(instr.Operands)-1].(Condition).Code
			if !verifiableConditions[code] {
				return fmt.Sprintf("condition code %s", code), false
			}
			dest := instr.Operands[0].(Register)
			width := widthOf(dest.Class)
			cond := flagsCondition(code, state.flags)
			whenTrue, whenFalse := constTerm(1, width), constTerm(0, width)
			if instr.Mnemonic == "csel" {
				var okT, okF bool
				whenTrue, okT = operandTerm(state, instr.Operands[1], width)
				whenFalse, okF = operandTerm(state, instr.Operands[2], width)
				if !okT || !okF {
					return "unbound register read", false
				}
			}
			state.write(dest, iteTerm(cond, whenTrue, whenFalse))
		case "tst":
			left := instr.Operands[0].(Register)
			width := widthOf(left.Class)
			l, okL := operandTerm(state, left, width)
			r, okR := operandTerm(state, instr.Operands[1], width)
			if !okL || !okR {
				return "unbound register read", false
			}
			state.flags = &flagsFact{left: l, right: r, width: width, kind: "and", indexReg: -1}
		case "bfc":
			// Clear the field: the destination with a hole.
			dest := instr.Operands[0].(Register)
			width := widthOf(dest.Class)
			lsb := instr.Operands[1].(Immediate).Value
			fieldWidth := instr.Operands[2].(Immediate).Value
			if lsb < 0 || fieldWidth < 1 || lsb+fieldWidth > int64(width) {
				return "a bit field outside the register", false
			}
			current, ok := state.read(dest)
			if !ok {
				return "unbound register read", false
			}
			hole := constTerm(^(mask(int(fieldWidth))<<uint(lsb))&mask(width), width)
			state.write(dest, binaryTerm("and", current, hole))
		case "ubfx", "ubfiz", "sbfx", "sbfiz", "bfi", "bfxil":
			dest := instr.Operands[0].(Register)
			width := widthOf(dest.Class)
			source, ok := operandTerm(state, instr.Operands[1], width)
			if !ok {
				return "unbound register read", false
			}
			lsb := instr.Operands[2].(Immediate).Value
			fieldWidth := instr.Operands[3].(Immediate).Value
			if lsb < 0 || fieldWidth < 1 || lsb+fieldWidth > int64(width) {
				return "a bit field outside the register", false
			}
			fieldMask := constTerm(mask(int(fieldWidth)), width)
			switch instr.Mnemonic {
			case "ubfx":
				state.write(dest, binaryTerm("and", binaryTerm("shr", source, constTerm(uint64(lsb), width)), fieldMask))
			case "ubfiz":
				state.write(dest, binaryTerm("shl", binaryTerm("and", source, fieldMask), constTerm(uint64(lsb), width)))
			case "sbfx":
				// Shift the field to the top, then arithmetic-shift it down.
				up := constTerm(uint64(int64(width)-lsb-fieldWidth), width)
				down := constTerm(uint64(int64(width)-fieldWidth), width)
				state.write(dest, binaryTerm("sar", binaryTerm("shl", source, up), down))
			case "sbfiz":
				// The field to the top, then arithmetic-shift it down to lsb.
				up := constTerm(uint64(int64(width)-fieldWidth), width)
				down := constTerm(uint64(int64(width)-fieldWidth-lsb), width)
				state.write(dest, binaryTerm("sar", binaryTerm("shl", source, up), down))
			case "bfi":
				current, ok := state.read(dest)
				if !ok {
					return "unbound register read", false
				}
				placed := binaryTerm("shl", binaryTerm("and", source, fieldMask), constTerm(uint64(lsb), width))
				hole := constTerm(^(mask(int(fieldWidth))<<uint(lsb))&mask(width), width)
				state.write(dest, binaryTerm("or", binaryTerm("and", current, hole), placed))
			case "bfxil":
				// Extract the field at lsb and insert it at the bottom.
				current, ok := state.read(dest)
				if !ok {
					return "unbound register read", false
				}
				extracted := binaryTerm("and", binaryTerm("shr", source, constTerm(uint64(lsb), width)), fieldMask)
				hole := constTerm(^mask(int(fieldWidth))&mask(width), width)
				state.write(dest, binaryTerm("or", binaryTerm("and", current, hole), extracted))
			}
		case "udiv", "sdiv":
			// The quotient as the uninterpreted operation (asm/floats_ops.go);
			// the lowering's msub then forms the remainder a - q*b.
			dest := instr.Operands[0].(Register)
			width := widthOf(dest.Class)
			n, okN := operandTerm(state, instr.Operands[1], width)
			m, okM := operandTerm(state, instr.Operands[2], width)
			if !okN || !okM {
				return "unbound register read", false
			}
			if instr.Mnemonic == "udiv" && m.kind == termConst && m.value != 0 && m.value&(m.value-1) == 0 {
				// An unsigned quotient by a constant power of two is the
				// shift — the spelling the Oak lowering and the
				// strength-reduced lowering use — so `va % page_size` as
				// `udiv; msub` (the un-reduced form the pilot's flag idiom
				// keeps) meets `va and 4095` at the bit level rather than
				// as an uninterpreted division.
				state.write(dest, binaryTerm("shr", n, constTerm(uint64(bits.TrailingZeros64(m.value)), width)))
				break
			}
			state.write(dest, floatTerm(instr.Mnemonic, width, n, m))
		case "umaddl", "smaddl":
			// xD = xA + ext32(wN) * ext32(wM): the element idiom's stride
			// multiply (docs/spec/94-assembler.md §9).
			dest := instr.Operands[0].(Register)
			n, okN := operandTerm(state, instr.Operands[1], 32)
			m, okM := operandTerm(state, instr.Operands[2], 32)
			a, okA := operandTerm(state, instr.Operands[3], 64)
			if !okN || !okM || !okA {
				return "unbound register read", false
			}
			signed := instr.Mnemonic == "smaddl"
			product := binaryTerm("mul", extendTerm(n, 32, 64, signed), extendTerm(m, 32, 64, signed))
			state.write(dest, binaryTerm("add", a, product))
		case "madd", "msub":
			dest := instr.Operands[0].(Register)
			width := widthOf(dest.Class)
			n, okN := operandTerm(state, instr.Operands[1], width)
			m, okM := operandTerm(state, instr.Operands[2], width)
			a, okA := operandTerm(state, instr.Operands[3], width)
			if !okN || !okM || !okA {
				return "unbound register read", false
			}
			product := binaryTerm("mul", n, m)
			if instr.Mnemonic == "madd" {
				state.write(dest, binaryTerm("add", a, product))
			} else {
				state.write(dest, binaryTerm("sub", a, product))
			}
		case "csinc":
			// Wd = cond ? Wn : Wm + 1 — the if-converted arm assigning 1
			// (`found = true`) selects from wzr (nativegen/select.go).
			if state.flags == nil || state.flags.unknown {
				return "csinc reading flags not produced by cmp/subs", false
			}
			code := instr.Operands[3].(Condition).Code
			if !verifiableConditions[code] {
				return fmt.Sprintf("condition code %s", code), false
			}
			dest := instr.Operands[0].(Register)
			width := widthOf(dest.Class)
			whenTrue, okT := operandTerm(state, instr.Operands[1], width)
			other, okF := operandTerm(state, instr.Operands[2], width)
			if !okT || !okF {
				return "unbound register read", false
			}
			state.write(dest, iteTerm(flagsCondition(code, state.flags), whenTrue, binaryTerm("add", other, constTerm(1, width))))
		case "cinc", "cneg":
			if state.flags == nil || state.flags.unknown {
				return fmt.Sprintf("%s reading flags not produced by cmp/subs", instr.Mnemonic), false
			}
			code := instr.Operands[2].(Condition).Code
			if !verifiableConditions[code] {
				return fmt.Sprintf("condition code %s", code), false
			}
			dest := instr.Operands[0].(Register)
			width := widthOf(dest.Class)
			source, ok := operandTerm(state, instr.Operands[1], width)
			if !ok {
				return "unbound register read", false
			}
			changed := binaryTerm("add", source, constTerm(1, width))
			if instr.Mnemonic == "cneg" {
				changed = binaryTerm("sub", constTerm(0, width), source)
			}
			state.write(dest, iteTerm(flagsCondition(code, state.flags), changed, source))
		case "ccmp":
			if state.flags == nil || state.flags.unknown {
				return "ccmp reading flags not produced by cmp/subs", false
			}
			code := instr.Operands[3].(Condition).Code
			if !verifiableConditions[code] {
				return fmt.Sprintf("condition code %s", code), false
			}
			left := instr.Operands[0].(Register)
			width := widthOf(left.Class)
			l, okL := operandTerm(state, left, width)
			r, okR := operandTerm(state, instr.Operands[1], width)
			if !okL || !okR {
				return "unbound register read", false
			}
			prior := flagsCondition(code, state.flags)
			state.flags = &flagsFact{left: l, right: r, width: width, cond: prior, elseNZCV: instr.Operands[2].(Immediate).Value, indexReg: -1}
		case "adrp":
			// A global's page address: a distinguished parameter the
			// completing `add :lo12:` recognizes.
			dest := instr.Operands[0].(Register)
			sym, isSym := instr.Operands[1].(Symbol)
			if !isSym {
				return "adrp without a symbol", false
			}
			state.write(dest, paramTerm(globalPageName(sym.Name), 64))
		case "neg", "mvn":
			dest := instr.Operands[0].(Register)
			width := widthOf(dest.Class)
			source, ok := operandTerm(state, instr.Operands[1], width)
			if !ok {
				return "unbound register read", false
			}
			if instr.Mnemonic == "neg" {
				state.write(dest, binaryTerm("sub", constTerm(0, width), source))
			} else {
				state.write(dest, binaryTerm("xor", source, constTerm(mask(width), width)))
			}
		default:
			if handled, reason, ok := stepISA(instr, state); handled {
				return reason, ok
			}
			op, verifiable := verifiableOps[instr.Mnemonic]
			if !verifiable || len(instr.Operands) != 3 {
				return fmt.Sprintf("instruction %s", instr.Mnemonic), false
			}
			dest := instr.Operands[0].(Register)
			if dest.Class == ClassSP {
				// sub/add sp, sp, #imm moves the frame (the checker keeps it
				// inside the declared frame and 16-byte aligned).
				imm, isImm := instr.Operands[2].(Immediate)
				if !isImm || (instr.Mnemonic != "add" && instr.Mnemonic != "sub") {
					return "stack pointer arithmetic that is not an immediate add/sub", false
				}
				if instr.Mnemonic == "sub" {
					state.disp += imm.Value
				} else {
					state.disp -= imm.Value
				}
				return "", true
			}
			if src, isReg := instr.Operands[1].(Register); isReg && src.Class == ClassSP && instr.Mnemonic == "add" {
				// add xN, sp, #imm: the frame address of an array or record.
				imm, isImm := instr.Operands[2].(Immediate)
				if !isImm {
					return "a frame address with a register offset", false
				}
				state.write(dest, frameAddressTerm(-state.disp+imm.Value))
				return "", true
			}
			left, okL := operandTerm(state, instr.Operands[1], widthOf(dest.Class))
			right, okR := operandTerm(state, instr.Operands[2], widthOf(dest.Class))
			if !okL || !okR {
				return "unbound register read", false
			}
			switch instr.Mnemonic {
			case "subs":
				state.flags = &flagsFact{left: left, right: right, width: widthOf(dest.Class), indexReg: -1}
			case "adds":
				state.flags = &flagsFact{left: left, right: right, width: widthOf(dest.Class), kind: "add", indexReg: -1}
			case "lsl", "lsr", "asr":
				if count, isReg := instr.Operands[2].(Register); isReg {
					state.noteVariableShift(count.Num)
				}
			}
			state.write(dest, binaryTerm(op, left, right))
		}
	}
	return "", true
}

// bindZeroTest records, on one side of a fork over a register's zero test
// (`cbz`, `cbnz`, `beqz`, `bnez`), what that side knows of the register:
// for a one-bit value (a `cset`), zero where the test says so and one where
// it is nonzero. An `assert(a && b)` lowers to a `cset` tested twice — once to
// skip the second test, once for the trap — and without this the path
// that skipped the second test forked on it again, a contradictory path
// that summarized every loop after the assert a second time.
func bindZeroTest(instr Instruction, state *symbolicState, taken bool) {
	var zeroWhenTaken bool
	switch instr.Mnemonic {
	case "cbz", "beqz":
		zeroWhenTaken = true
	case "cbnz", "bnez":
		zeroWhenTaken = false
	default:
		return
	}
	reg, isReg := instr.Operands[0].(Register)
	if !isReg {
		return
	}
	value, ok := state.read(reg)
	if !ok {
		return
	}
	width := widthOf(reg.Class)
	if significantBits(value) != 1 {
		// A wider value keeps its term on both edges. Bound to zero on
		// one edge, the register holds two terms over the paths that
		// follow, and whatever reads it after they meet reads a
		// conditional over those paths where the Oak body reads one
		// name: the length of a span behind `len(bytes) > 0`, read by
		// every loop after it (stdlib/literals.oak, feed_prepared),
		// took the coupling search past its work budget. The path
		// condition still holds the test.
		return
	}
	var known uint64
	if taken != zeroWhenTaken {
		known = 1
	}
	refined := constTerm(known, width)
	if reg.Class == ClassW {
		// CBZ/CBNZ observes Wn without writing it. The decision says
		// nothing about bits 63:32 of Xn, which survive both edges.
		reg.Class = ClassX
		whole, _ := state.read(reg)
		upper := binaryTerm("and", whole, constTerm(0xffffffff00000000, 64))
		refined = binaryTerm("or", upper, constTerm(known, 64))
	}
	state.write(reg, refined)
}

// branchCondition is the taken-condition of a conditional branch: b.cond
// reads the flags; cbz/cbnz compare a register with zero; tbz/tbnz test one
// bit (Oak.AssemblerSemantics.cbz, tbz).
func branchCondition(instr Instruction, state *symbolicState) (*term, string, bool) {
	if rv64ConditionalBranches[instr.Mnemonic] {
		return rv64BranchCondition(instr, state)
	}
	switch instr.Mnemonic {
	case "b.":
		if instr.Cond == "al" || instr.Cond == "nv" {
			return constTerm(1, 1), "", true
		}
		if state.flags == nil || state.flags.unknown {
			return nil, "b.cond reading flags no cmp/subs/adds produced", false
		}
		if !verifiableConditions[instr.Cond] {
			return nil, fmt.Sprintf("condition code %s", instr.Cond), false
		}
		return flagsCondition(instr.Cond, state.flags), "", true
	case "cbz", "cbnz":
		reg := instr.Operands[0].(Register)
		value, ok := state.read(reg)
		if !ok {
			return nil, "unbound register read", false
		}
		code := "eq"
		if instr.Mnemonic == "cbnz" {
			code = "ne"
		}
		return cmpTerm(code, value, constTerm(0, widthOf(reg.Class))), "", true
	case "tbz", "tbnz":
		reg := instr.Operands[0].(Register)
		value, ok := state.read(reg)
		if !ok {
			return nil, "unbound register read", false
		}
		bit := instr.Operands[1].(Immediate).Value
		width := widthOf(reg.Class)
		if bit < 0 || bit >= int64(width) {
			return nil, "a bit test past the register width", false
		}
		code := "eq"
		if instr.Mnemonic == "tbnz" {
			code = "ne"
		}
		masked := binaryTerm("and", value, constTerm(uint64(1)<<uint(bit), width))
		return cmpTerm(code, masked, constTerm(0, width)), "", true
	}
	return nil, fmt.Sprintf("instruction %s", instr.Mnemonic), false
}

func operandTerm(state *symbolicState, operand Operand, width int) (*term, bool) {
	switch o := operand.(type) {
	case Register:
		return state.read(o)
	case Immediate:
		return constTerm(uint64(o.Value)<<uint(o.Shift), width), true
	case Shifted:
		value, ok := state.read(o.Reg)
		if !ok {
			return nil, false
		}
		op := map[string]string{"lsl": "shl", "lsr": "shr", "asr": "sar", "ror": "ror"}[o.Kind]
		return binaryTerm(op, value, constTerm(uint64(o.Amount), value.width)), true
	case Extended:
		value, ok := state.read(o.Reg)
		if !ok {
			return nil, false
		}
		from := map[string]int{"uxtb": 8, "sxtb": 8, "uxth": 16, "sxth": 16, "uxtw": 32, "sxtw": 32, "uxtx": 64, "sxtx": 64}[o.Kind]
		extended := extendTerm(value, from, width, o.Kind[0] == 's')
		if o.Amount == 0 {
			return extended, true
		}
		return binaryTerm("shl", extended, constTerm(uint64(o.Amount), width)), true
	}
	return nil, false
}

// --- the Oak specification ----------------------------------------------

var oakOps = map[string]string{"+": "add", "-": "sub", "*": "mul", "&": "and", "|": "or", "^": "xor", "<<": "shl", ">>": "shr"}

// lowerVariableShift lowers `x << n` / `x >> n` of an unsigned operand
// whose count may reach the width for the assembler verifier
// (docs/spec/94-assembler.md §8, variable shift counts). Oak traps at the
// width (docs/spec/10-syntax.md §3b) and so does the native code — the
// backends guard the count and the executor drops the trapping path — so
// the equivalence is over the counts below the width, where Oak's shift is
// the machine's. The machine shifts at its register width modulo that
// width: the term is the shift at the register width, truncated back, so
// that on the dropped counts it is the machine's value rather than a
// claim about Oak (Oak.Shifts.shift_below_width; a claim over every
// input, with the trapping path's condition forgotten at the fork). A
// signed operand keeps the refusal: the backends leave those bodies to C.
func (lo *oakLowering) lowerVariableShift(e *ast.InfixExpression, op string, left, right *term, width int) (*term, string, bool) {
	_, signed, isScalar := lo.operandContract(e)
	if !isScalar || signed {
		return nil, "a non-constant shift count of a signed operand", false
	}
	if lo.concrete != nil || lo.trapDomainTracked {
		// A count at the width is Oak trapping on this
		// input (on this path), and the run stops there.
		lo.addTrap(cmpTerm("hs", right, constTerm(uint64(width), right.width)))
		if lo.witnessTrapped {
			return nil, "a shift count reaching the width on this input", false
		}
	}
	if lo.shiftGuardMax > uint64(width) {
		// The machine's shift ran under no trap guard at Oak's width, so
		// Oak traps where the machine wraps: no claim.
		return nil, "a non-constant shift count (the machine's shift is not guarded at the width)", false
	}
	reg := 64
	if width <= 32 && (lo.arch != ArchRV64 || width == 32) {
		// AArch64 shifts a narrow operand in a w register; RV64 shifts
		// a 32-bit operand with sllw/srlw and a narrower one at XLEN.
		reg = 32
	}
	if reg == width {
		return binaryTerm(op, left, right), "", true
	}
	return truncate(binaryTerm(op, zeroExtend(left, reg), zeroExtend(right, reg)), width), "", true
}

// oakComparisons maps Oak's comparison operators to the condition code
// whose flag reading is that comparison, per signedness of the operands.
var oakComparisons = map[string][2]string{
	"==": {"eq", "eq"}, "!=": {"ne", "ne"},
	"<": {"lo", "lt"}, "<=": {"ls", "le"}, ">": {"hi", "gt"}, ">=": {"hs", "ge"},
}

// oakLowering carries the parameter contract: declared widths and
// signedness (i8/i16/i32/i64 compare signed, everything else unsigned),
// and the span/view parameters with their element widths.
type oakLowering struct {
	exactSignedPowerOfTwo     bool // enabled for current theorem obligations
	exactUnsignedByteDivision bool
	checkedTypes              *typechecker.TypeEnvironment
	spanReader                spanReader
	primitiveScope            map[string]ast.Expression // exact lexical source types, inference only
	inferredLocalSeen         bool
	inferenceBlocked          bool // monotonic: legacy explicit shadow/rebinding occurred

	// expandCallApplications recovers body-level proofs after machine inlining.
	expandCallApplications bool
	// abstractAllPureCalls enables Tier-1 compositional summaries for all pure
	// finite callees regardless of bit-width.
	abstractAllPureCalls bool
	pureMemo             map[pureCallKey]bool
	// nans, set for a theorem, gives every application of a floating-point
	// operation a NaN of its own where its result is one (asm/floats_nan.go;
	// docs/spec/20-types.md section 11.3.3). The verifier leaves it nil:
	// a unit and its body apply the same operation terms.
	nans *someNaNs
	// Machine lowering records eligible callees. Source lowering keeps only
	// those calls opaque and expands the bodies of helpers the machine inlined.
	recordApplications  map[string]bool
	allowedApplications map[string]bool
	// returnSlot names the local the body builds in the result area
	// (ReturnSlotLocal); its large array fields are span memories, as
	// are those of the frame locals in spanFieldLocals (the backend's
	// named frame objects, `local.field`).
	returnSlot      string
	spanFieldLocals map[string]bool
	// breakForms caches the flag form of each loop whose body breaks
	// (asm/break_form.go); breakNames refuses two such loops on one line.
	breakForms map[*ast.WhileStatement]*breakForm
	breakNames map[string]*ast.WhileStatement
	params     map[string]int
	signed     map[string]bool
	spans      map[string]spanContract
	// writableSpans names the function's `[*]T` parameters: the spans a
	// loop body may store through, which take a loop's memory marker on
	// both sides (loopEvent, summarizeLoop).
	writableSpans map[string]bool
	// tagDomains: every union tag parameter with its variants' tag values
	// (recordTagDomains); the decision is over inputs inside them.
	tagDomains map[string][]int64
	// tableLens: the program's constant tables by Oak name with their
	// element counts; a table reads as a span (spans holds its contract)
	// whose length is the constant (declareTables).
	tableLens map[string]int64
	// longArrays are the globals and tables with more elements than the
	// verifier counts (maxVerifiedArrayLength), by name: not declared, and
	// named in the refusal of a body that reads or writes one.
	longArrays map[string]int64
	// declaredTables distinguishes read-only table roots from mutable global
	// arrays, whose lengths also live in tableLens. Tables may additionally
	// have Globals entries retained for source declaration provenance.
	declaredTables map[string]bool
	// constantTables are the program's constant tables handed to the
	// theorem decider (Declarations.Tables), read by value (constantTable).
	constantTables map[string]ConstantTable
	locals         map[string]*oakLocal // statement-body locals, in declaration scope
	concrete       map[string]uint64    // a witness run: parameters are these constants
	// work counts the loop iterations this lowering has run, its inlined
	// callees' included (loweringWorkBudget): a body whose unrolled loops
	// inline callees that unroll their own (the BDD apply's, sixty-four
	// trips each way) is left to the machine comparison's budgets rather
	// than lowered for minutes.
	work      int
	loops     []*loopEvent // data-dependent loops met, in creation order
	loopStack []int        // indices of the loops whose bodies are being lowered
	// forceLoopEvents aligns the source's exact induction boundary with a
	// machine bottom-tested loop summarized at its proved-true body entry.
	// Keys are the shared one-based loop-event indices.
	forceLoopEvents map[int]bool
	fresh           map[string]int // loop-carried fresh symbols -> width
	// externSite and externSeq name an extern binding's result: the
	// source line of the call the outermost inlined callee was entered
	// at (the machine's `bl` line for a call summary) and the extern
	// call's sequence within that callee's lowering (lowerExternCall).
	externSite int
	externSeq  int
	externs    map[string]*ast.FunctionStatement // the program's extern bindings, by Oak name (Function.Externs)
	// zeroSpans are the spans whose entry contents are zero (a zero-filled
	// owned array past largeArrayElements, declared as a span); localSpans
	// those that are the body's own arrays, or an inlined callee's
	// (declareLocal), with their element widths in localSpanWidths, which
	// outlive the callee's scope: the loop proof meets the callee's array
	// as a marked memory of the caller's body.
	zeroSpans       map[string]bool
	localSpans      map[string]bool
	localSpanWidths map[string]int
	// arch is the lane an asm unit's Oak body is lowered against ("" for
	// the theorem decider): the RV64 lane's quotients are its own
	// operations (asm/floats_ops.go rv.udiv, rv.sdiv).
	arch        string
	quantifiers int // quantifier binders minted (lowerQuantifier)
	// quantifierTraps collects the trap conditions of the quantifier body
	// being lowered (nil outside one); reach the theorem's quantifier
	// traps, each closed over its binders (lowerQuantifier), which the
	// decider proves impossible before a quantifier term stands for its
	// quantifier (lowerTheorem, dischargeObligations).
	quantifierTraps    *[]*term
	reach              []*term
	conditionalOperand bool // a nonconstant short-circuit guard controls this operand
	// scope numbers the call scope the lowering is in (0 for the body
	// itself, then one more for each inlined callee entered, never
	// reused); scopes counts them; scopeParams names the current callee's
	// parameters; guardScope is the scope of the innermost nonconstant
	// short-circuit guard (calleeLocalPlace).
	scope, scopes, guardScope int
	scopeParams               map[string]bool
	// unwinding is, in the theorem decider, how many iterations a
	// data-dependent loop is unrolled to (unwindLoop; 0 elsewhere, where
	// such a loop is an induction event), and unwound the conditions,
	// each under its path, under which a loop would run past them: the
	// decider proves them false (lowerTheorem, dischargeObligations).
	unwinding int
	unwound   []*term
	// resultChunk: for a record result of two register chunks, the chunk
	// this lowering's resultTerm packs (Verify runs one chunk at a time).
	resultChunk int
	// reads are the body's reads of span memory through the write log, by
	// node (spanRead), for the aligned fast path's alignReads.
	reads map[*term]spanRead
	// globals are the mutable top-level scalars the body addresses
	// (Function.Globals): a read of one is the parameter `global:NAME` of
	// the proof, the value the cell holds on entry; a write leaves the body
	// trusted (docs/spec/94-assembler.md §9).
	globals map[string]Global
	// recordSpans are the span parameters of records (recordSpanArg): a
	// field of an element lowers to the same select term the executor
	// forms from the element address.
	recordSpans map[string]recordSpanArg
	// cells: the globals as statement-body locals — declared by
	// prepareLowering at their entry values, so assignments, reads, and the
	// conditional merging of locals model the cells; their final values
	// are the Oak side's written state.
	cells map[string]*oakLocal
	// writes: the stores the body makes through span parameters, by
	// parameter, in program order, each under its path condition
	// (asm/effects.go); reads consult them before the entry memory.
	writes map[string][]*spanWrite
	// spanAlias maps an inlined callee's span parameter to the caller's
	// span it was passed (asm/effects.go): the callee's reads and writes
	// are spelled in the caller's names, so they share its memory.
	spanAlias map[string]string
	// spanOffset and spanLen: for a span parameter standing for a derived
	// span (`subslice(v, start, n)` of the caller's span), the 32-bit index
	// offset into the root and the length term (asm/derived_spans.go).
	// Large owned arrays bind their declared element count in spanLen.
	spanOffset map[string]*term
	spanLen    map[string]*term
	// views: the span or view locals over aggregate locals (asm/agg_views.go).
	views map[string]aggView
	// bounds memoizes maxValue over the lowering's terms (asm/range.go).
	bounds map[*term]uint64
	// loopBase offsets the indices of the loop events this lowering
	// creates: a callee lowered inside a call summary numbers its loops
	// after the caller's, so the fresh symbols `loop<k>.<var>` of the two
	// sides — which inline the same callee body — coincide (asm/loops.go).
	loopBase int
	// rootContracts holds the element contracts of the caller-rooted
	// writable spans a loop marks (loopEvent), for a callee lowering whose
	// own span names are aliases of them.
	rootContracts map[string]spanContract
	// functions are the program's functions a body may call; a call to one
	// in the subset is inlined (inlineCall). Nil outside the theorem decider.
	functions map[string]*ast.FunctionStatement
	inlining  map[string]bool // callees on the inlining stack, against recursion
	// edgeWitnesses is how many witness inputs of a loop proof stand at
	// an edge of a parameter's type or at a constant of the body
	// (loopWitnessEdgeInputs), and edgeWitnessesRan how many of them ran
	// to an end and agreed: what the unit's line says of them.
	edgeWitnesses, edgeWitnessesRan int
	// contentWitnesses is how many witness inputs name a memory other
	// than the fixed one (witnessContentInputs), and contentWitnessesRan
	// how many of them ran to an end on both sides.
	contentWitnesses, contentWitnessesRan int
	// guards are the program's refinements (Guard); a construction lowers
	// to its argument with the predicate as a trap obligation. Nil outside
	// the theorem decider.
	guards map[string]Guard
	// unitConstructions lets the unit verifier read a construction of a
	// refinement the unit's program declares (unitGuard); set by
	// prepareLowering alone.
	unitConstructions bool
	// trapsTracked lets a body contain a construct that traps on some
	// inputs — a variable shift count reaching the width — by recording
	// the trap condition in traps instead of refusing the body; the
	// theorem decider proves every recorded condition impossible. The asm
	// verifier leaves it off: there the machine wraps where Oak traps.
	trapsTracked bool
	traps        []*term
	// trapDomainTracked collects source traps for the independent
	// machine-trap admission checks. Unlike trapsTracked, it
	// retains the assembler lowering's loop and value policies.
	trapDomainTracked bool
	// importingMachineLoops retains each summarized native callee's header and
	// body traps in its own induction event. First-iteration projections are
	// additional source evidence for hoisted guards, not new machine guards.
	importingMachineLoops bool
	// projectedTraps records optional first-iteration evidence in a source
	// scope. Direct guards usually suffice for an unhoisted machine check.
	projectedTraps map[*term]bool
	// witnessTrapped: in a witness run (concrete), a trap condition held
	// on the input — Oak traps there (addTrap). The witness comparisons
	// skip such an input, and the machine trapping on an input without it
	// is a mismatch (machineTrapsWhereOakYields, verifyLoops).
	witnessTrapped bool
	// witnessMemo shares the values of subterms across the witness run's
	// trap evaluations (the path conditions and indices repeat).
	witnessMemo mapMemo
	// machineTrap is the asm side's trap condition (pathExecutor.trap):
	// the inputs on which the machine trapped leave the value/effect
	// comparison domain. Proofs separately justify this exclusion in
	// verifyTrapDomain or decideLoopTrapDomains; it is not their premise.
	machineTrap *term
	// shiftGuardMax: the executor's largest trap bound over the register
	// count shifts it ran (pathNotes); a variable shift count lowers only
	// under a guard at or below its width.
	shiftGuardMax uint64
	// floats names the parameters and locals of f32/f64 type (their width),
	// whose operations and comparisons are IEEE (asm/floats_lowering.go).
	floats      map[string]int
	freshFloats int
	// path is the condition under which the construct being lowered runs
	// (nil: always) — the branches of conditionals and the right operands
	// of the short-circuit operators taken so far — so a recorded trap is
	// an obligation only where the program reaches it.
	path *term
	// The program's record and tagged-union declarations (asm.Function
	// Records/ADTs) and the shapes resolved from them.
	records map[string]*ast.RecordLiteral
	adts    map[string]*ast.ADTType
	// constants are the program's folded constant globals
	// (asm.Function.Constants): an identifier naming one is that value.
	constants map[string]Constant
	types     map[string]*oakType
	// System effects (asm/system_effects.go). systemEffects admits the
	// instruction functions with an effect among the top-level statements
	// of the body (prepareLowering sets it for the verified function's own
	// lowering; a callee's summary never has it); unitDepth counts the unit
	// bodies being lowered (1: the function's own); sysEvents are the
	// events so far, in evaluation order; sysEnded follows an exception
	// return.
	systemEffects bool
	unitDepth     int
	sysEvents     []*sysEvent
	sysEnded      bool
	// sysSkipped: an atomic fence was lowered where no event is recorded
	// (reached through a call, in a conditional or a loop, in a value):
	// the event list is then not the body's whole.
	sysSkipped bool
	// Ordering and fences (asm/ordering.go): the fences passed over, each
	// with the outermost inlined call it was reached through (fenceCall
	// numbers those calls; 0 outside any), and what the atomic operations
	// ask of each span's cells.
	passedFences []passedFence
	fenceCall    int
	fenceCalls   int
	fenceCallee  string
	orderDemands map[string]*orderDemand
	// orderLog: the atomic operations' accesses in evaluation order, each
	// with the order it asks and the condition under which it runs;
	// lastRead is the latest read through a span's write log.
	orderLog []orderAccess
	lastRead spanRead
}

// oakLocal is a typed local of a statement body: its current symbolic
// value (assignments replace it) at its declared width and signedness — or,
// for a record, tagged union, or owned array, the aggregate holding a term
// per scalar leaf.
type oakLocal struct {
	value  *term
	width  int
	signed bool
	agg    *oakValue
	// param: the aggregate is a parameter's own (paramAggregate), not a
	// local's copy of one: a record argument's array field is read as a
	// memory (elementUnderIndexTerm) where a copy's is the frame's.
	param bool
}

// oakType is the shape of a local: a scalar, a declared record, a tagged
// union (the u32 tag and one payload per carrying variant), or an owned
// array of a fixed length.
type oakType struct {
	kind   oakKind
	width  int
	signed bool
	float  bool // a scalar that is an IEEE bit pattern (the syntax table only)
	// refinement names the refinement a scalar's type is (lo.guards): the
	// scalar is its base, and a theorem's parameter leaf of it holds the
	// predicate as a hypothesis (refinementHypothesis).
	refinement string
	name       string
	fields     []oakField   // record
	variants   []oakVariant // adt
	elem       *oakType     // array
	length     int64
}

type oakKind int

const (
	oakScalar oakKind = iota
	oakRecord
	oakADT
	oakArray
)

type oakField struct {
	name string
	typ  *oakType
}

type oakVariant struct {
	name    string
	tag     int64
	payload *oakType // nil for a bare variant
	// excluded: no value of the type is this variant (ast.ADTVariant.
	// Excluded, set by the checker on an instance of an indexed sum
	// type). It keeps its tag and its place; a well-typed input never
	// holds it (recordTagDomains, tagsNameVariants). False where the
	// checker has not decided, so an unknown variant is a possible one.
	excluded bool
}

// oakValue is a value of an oakType: a term at a scalar leaf, the fields
// of a record (an ADT's "tag" leaf and payload fields named by variant), or
// the elements of an array. Aggregates are trees of leaves, so every
// operation on them is a copy, a leaf read, or a leaf write.
type oakValue struct {
	typ    *oakType
	scalar *term
	fields map[string]*oakValue
	elems  []*oakValue
	// span names the local span memory that holds this array's elements
	// (a result record's large array field, declareReturnSlot): reads
	// and writes go through lo.writes[span], and a whole read
	// materializes the elements (materialized).
	span string
}

// hasSpan reports a span-backed array anywhere in the value.
func (v *oakValue) hasSpan() bool {
	if v == nil {
		return false
	}
	if v.span != "" {
		return true
	}
	for _, field := range v.fields {
		if field.hasSpan() {
			return true
		}
	}
	for _, elem := range v.elems {
		if elem.hasSpan() {
			return true
		}
	}
	return false
}

func (v *oakValue) copy() *oakValue {
	if v == nil {
		return nil
	}
	out := &oakValue{typ: v.typ, scalar: v.scalar, span: v.span}
	if v.fields != nil {
		out.fields = make(map[string]*oakValue, len(v.fields))
		for name, field := range v.fields {
			out.fields[name] = field.copy()
		}
	}
	if v.elems != nil {
		out.elems = make([]*oakValue, len(v.elems))
		for i, elem := range v.elems {
			out.elems[i] = elem.copy()
		}
	}
	return out
}

// overwriteValue copies src into dst without replacing aggregate nodes.
// Assignments resolve their destination before lowering the right-hand side;
// a conditional on that side snapshots and restores locals. Keeping the
// nodes stable ensures the resolved destination still belongs to its local
// after the restore rather than naming a detached pre-branch copy.
func overwriteValue(dst, src *oakValue) {
	dst.typ = src.typ
	dst.scalar = src.scalar
	if src.fields == nil {
		dst.fields = nil
	} else {
		if dst.fields == nil {
			dst.fields = make(map[string]*oakValue, len(src.fields))
		}
		for name := range dst.fields {
			if _, present := src.fields[name]; !present {
				delete(dst.fields, name)
			}
		}
		for name, field := range src.fields {
			if current := dst.fields[name]; current != nil {
				overwriteValue(current, field)
			} else {
				dst.fields[name] = field.copy()
			}
		}
	}
	if src.elems == nil {
		dst.elems = nil
	} else {
		if len(dst.elems) != len(src.elems) {
			current := dst.elems
			dst.elems = make([]*oakValue, len(src.elems))
			copy(dst.elems, current)
		}
		for i, elem := range src.elems {
			if dst.elems[i] != nil {
				overwriteValue(dst.elems[i], elem)
			} else {
				dst.elems[i] = elem.copy()
			}
		}
	}
}

// leaves visits every scalar leaf of two values of one type in step.
func leaves(a, b *oakValue, visit func(a, b *oakValue)) {
	if a.scalar != nil || b.scalar != nil {
		visit(a, b)
		return
	}
	for name, field := range a.fields {
		leaves(field, b.fields[name], visit)
	}
	for i, elem := range a.elems {
		leaves(elem, b.elems[i], visit)
	}
}

// oakTypeOf resolves a local's declared type expression.
func (lo *oakLowering) oakTypeOf(expr ast.Expression) (*oakType, bool) {
	if shape, isVector := vectorShape(expr); isVector {
		// A fixed vector: its lane array (asm/verify_simd.go), one shared
		// type per shape so a callee's declared result is the caller's.
		return lo.vectorType(shape), true
	}
	if width, signed, ok := contractBits(expr); ok {
		text := typeText(expr)
		return &oakType{kind: oakScalar, width: width, signed: signed, float: text == "f32" || text == "f64"}, true
	}
	switch e := expr.(type) {
	case *ast.Identifier:
		if typechecker.BuiltinTypeName(e.Value) {
			// Where a type is written a builtin's name is the builtin,
			// whatever the program declares under it: `int: type = u32
			// where value > 5` makes `int(x)` a construction and leaves a
			// field `f: int` the builtin. The fixed widths were taken
			// above; the others (int, uint, ptr, uptr, u128, the storage
			// floats, string, never, any) have no model here, and read
			// through the guard a field of one was the refinement's base
			// under its predicate: a theorem over the record assumed
			// `value > 5` of a field that holds -3.
			return nil, false
		}
		if guard, isRefinement := lo.guards[e.Value]; isRefinement {
			// A refinement is its base (docs/spec/20-types.md section 12),
			// a field of one included; the predicate is a construction's
			// trap obligation and a parameter's hypothesis.
			base, ok := lo.oakTypeOf(guard.Base)
			if !ok || base.kind != oakScalar {
				return nil, false
			}
			refined := *base
			refined.refinement = e.Value
			return &refined, true
		}
		return lo.namedType(e.Value)
	case *ast.IndexExpression:
		if e.Dot {
			return nil, false
		}
		if length, isLit := e.Index.(*ast.IntegerLiteral); isLit && length.Value > maxVerifiedArrayLength {
			// The verifier counts an array in 32 bits: a longer one is
			// not a type it reads (maxVerifiedArrayLength).
			return nil, false
		}
		if length, isLit := e.Index.(*ast.IntegerLiteral); isLit && length.Value > 0 {
			if elem, ok := lo.oakTypeOf(e.Left); ok {
				return &oakType{kind: oakArray, elem: elem, length: length.Value}, true
			}
		}
		// An instantiation (Option[u32]): the specialized declaration under
		// its mangled name.
		if name, ok := TypeApplicationName(expr); ok {
			return lo.namedType(name)
		}
	}
	return nil, false
}

// namedType resolves a declared record or tagged union (cached; a type
// containing itself fails).
func (lo *oakLowering) namedType(name string) (*oakType, bool) {
	if typ, done := lo.types[name]; done {
		return typ, typ != nil
	}
	if typechecker.BuiltinTypeName(name) {
		// A builtin's name is not a declaration's (oakTypeOf).
		return nil, false
	}
	if lo.types == nil {
		lo.types = map[string]*oakType{}
	}
	lo.types[name] = nil // placing: a cycle resolves to failure
	if literal, isRecord := lo.records[name]; isRecord {
		typ := &oakType{kind: oakRecord, name: name}
		for _, field := range literal.FieldOrder {
			fieldType, ok := lo.oakTypeOf(field.Value)
			if !ok {
				return nil, false
			}
			typ.fields = append(typ.fields, oakField{name: field.Name, typ: fieldType})
		}
		lo.types[name] = typ
		return typ, true
	}
	if adt, isADT := lo.adts[name]; isADT {
		if adt.Refinement != nil {
			// A refinement is its base, not a sum type of one variant;
			// oakTypeOf reads it by its guard where the decider handed
			// one over, and nothing else models it.
			return nil, false
		}
		typ := &oakType{kind: oakADT, name: name}
		for i, variant := range adt.Variants {
			v := oakVariant{name: variant.Name.Value, tag: int64(i), excluded: variant.Excluded}
			if i < len(adt.TagValues) {
				v.tag = int64(adt.TagValues[i])
			}
			if variant.Payload != nil {
				payload, ok := lo.oakTypeOf(variant.Payload)
				if !ok {
					return nil, false
				}
				v.payload = payload
			}
			typ.variants = append(typ.variants, v)
		}
		lo.types[name] = typ
		return typ, true
	}
	return nil, false
}

func (t *oakType) variant(name string) (oakVariant, bool) {
	for _, v := range t.variants {
		if v.name == name {
			return v, true
		}
	}
	return oakVariant{}, false
}

func (t *oakType) field(name string) (*oakType, bool) {
	for _, f := range t.fields {
		if f.name == name {
			return f.typ, true
		}
	}
	return nil, false
}

// zeroLeaves counts the leaves zeroValue builds for a type: one for a
// scalar, the fields' for a record, the tag's and every payload's for a
// sum, and the length times the element's for an array, whose every
// element counts for one at least: an element with no leaf is still a
// value zeroValue makes. The count stops growing one past zeroValueLeaves,
// which is all its callers ask of it, so no product overflows.
func zeroLeaves(typ *oakType) uint64 {
	if typ == nil {
		return 0
	}
	add := func(total, leaves uint64) uint64 {
		if total += leaves; total > zeroValueLeaves {
			return zeroValueLeaves + 1
		}
		return total
	}
	switch typ.kind {
	case oakScalar:
		return 1
	case oakRecord:
		total := uint64(0)
		for _, f := range typ.fields {
			total = add(total, zeroLeaves(f.typ))
		}
		return total
	case oakADT:
		total := uint64(1)
		for _, v := range typ.variants {
			total = add(total, zeroLeaves(v.payload))
		}
		return total
	default:
		if typ.length <= 0 {
			return 0
		}
		element := max(1, zeroLeaves(typ.elem))
		if uint64(typ.length) > zeroValueLeaves/element {
			return zeroValueLeaves + 1
		}
		return uint64(typ.length) * element
	}
}

// zeroValueWithin is zeroValue under the bound: it declines, with the
// reason, a type whose zero value has more than zeroValueLeaves leaves, and
// builds nothing of it.
func zeroValueWithin(typ *oakType) (*oakValue, string, bool) {
	if zeroLeaves(typ) > zeroValueLeaves {
		return nil, zeroValueTooLarge(typ), false
	}
	return zeroValue(typ), "", true
}

// zeroValueTooLarge is the reason the lowering declines a zero value: the
// type and the bound.
func zeroValueTooLarge(typ *oakType) string {
	return fmt.Sprintf("a value of %s with more than %d leaves", zeroTypeText(typ), uint64(zeroValueLeaves))
}

// zeroTypeText spells a type for zeroValueTooLarge as the source writes
// it, an array with its element (`[65536][256]u8`), where describe says
// what a scalar is.
func zeroTypeText(typ *oakType) string {
	switch {
	case typ == nil:
		return "nothing"
	case typ.name != "":
		return typ.name
	case typ.refinement != "":
		return typ.refinement
	case typ.kind == oakArray:
		return fmt.Sprintf("[%d]%s", typ.length, zeroTypeText(typ.elem))
	case typ.kind != oakScalar:
		return typ.describe()
	case typ.float:
		return fmt.Sprintf("f%d", typ.width)
	case typ.width == 1:
		return "Bool"
	case typ.signed:
		return fmt.Sprintf("i%d", typ.width)
	}
	return fmt.Sprintf("u%d", typ.width)
}

// zeroValue is the all-zero value of a type (a value-less array local). It
// builds every leaf, so a caller that takes a type the program wrote asks
// zeroValueWithin; checkedValue builds a Result it has checked to be a
// scalar beside two tags.
func zeroValue(typ *oakType) *oakValue {
	switch typ.kind {
	case oakScalar:
		return &oakValue{typ: typ, scalar: constTerm(0, typ.width)}
	case oakRecord:
		out := &oakValue{typ: typ, fields: map[string]*oakValue{}}
		for _, f := range typ.fields {
			out.fields[f.name] = zeroValue(f.typ)
		}
		return out
	case oakADT:
		out := &oakValue{typ: typ, fields: map[string]*oakValue{"tag": {typ: &oakType{kind: oakScalar, width: 32}, scalar: constTerm(0, 32)}}}
		for _, v := range typ.variants {
			if v.payload != nil {
				out.fields[v.name] = zeroValue(v.payload)
			}
		}
		return out
	default:
		out := &oakValue{typ: typ}
		for i := int64(0); i < typ.length; i++ {
			out.elems = append(out.elems, zeroValue(typ.elem))
		}
		return out
	}
}

// aggregateValue lowers an expression of an aggregate type: a typed record
// literal, a variant, an array literal, or a copy of a place.
func (lo *oakLowering) aggregateValue(expr ast.Expression, typ *oakType) (*oakValue, string, bool) {
	switch e := expr.(type) {
	case *ast.RecordLiteral:
		if typ.kind != oakRecord {
			return nil, "a record literal for a non-record", false
		}
		if e.TypeName != nil && e.TypeName.Value != typ.name {
			return nil, fmt.Sprintf("a %s literal where %s is expected", e.TypeName.Value, typ.name), false
		}
		out := &oakValue{typ: typ, fields: map[string]*oakValue{}}
		for _, f := range typ.fields {
			value, given := e.Fields[f.name]
			if !given {
				return nil, fmt.Sprintf("a %s literal without the field %s", typ.name, f.name), false
			}
			fieldValue, reason, ok := lo.valueOf(value, f.typ)
			if !ok {
				return nil, reason, false
			}
			out.fields[f.name] = fieldValue
		}
		return out, "", true
	case *ast.VariantExpression:
		if typ.kind != oakADT {
			return nil, "a variant for a non-union", false
		}
		if e.TypeName != nil && e.TypeName.Value != typ.name {
			return nil, fmt.Sprintf("a %s variant where %s is expected", e.TypeName.Value, typ.name), false
		}
		variant, known := typ.variant(e.Variant.Value)
		if !known {
			return nil, fmt.Sprintf("the variant %s of %s", e.Variant.Value, typ.name), false
		}
		// The value carries the zero of every variant's payload beside the
		// tag, so a sum with one huge payload is too large whichever
		// variant this is.
		out, reason, ok := zeroValueWithin(typ)
		if !ok {
			return nil, reason, false
		}
		out.fields["tag"].scalar = constTerm(uint64(variant.tag), 32)
		if (e.Payload == nil) != (variant.payload == nil) {
			return nil, fmt.Sprintf("the variant %s.%s with the wrong payload shape", typ.name, e.Variant.Value), false
		}
		if e.Payload != nil {
			payload, reason, ok := lo.valueOf(e.Payload, variant.payload)
			if !ok {
				return nil, reason, false
			}
			out.fields[variant.name] = payload
		}
		return out, "", true
	case *ast.ArrayLiteral:
		if typ.kind != oakArray || int64(len(e.Elements)) != typ.length {
			return nil, "an array literal of the wrong shape", false
		}
		out := &oakValue{typ: typ}
		for _, element := range e.Elements {
			value, reason, ok := lo.valueOf(element, typ.elem)
			if !ok {
				return nil, reason, false
			}
			out.elems = append(out.elems, value)
		}
		return out, "", true
	case *ast.Identifier, *ast.IndexExpression:
		if ident, isIdent := expr.(*ast.Identifier); isIdent && lo.localSpans[ident.Value] {
			// A large owned array declared as a span, read whole: each
			// element through the log (localSpanValue), within the bound
			// a value is built to (zeroValueLeaves).
			if typ := lo.localSpanType(ident.Value); uint64(typ.length) > zeroValueLeaves {
				return nil, fmt.Sprintf("reading %s whole: %s", ident.Value, zeroValueTooLarge(typ)), false
			}
			return lo.localSpanValue(ident.Value), "", true
		}
		place, reason, ok := lo.readPlace(expr)
		if !ok {
			return nil, reason, false
		}
		if spanReadLeaves(place) > zeroValueLeaves {
			return nil, fmt.Sprintf("reading %s whole: %s", expr.String(), zeroValueTooLarge(place.typ)), false
		}
		place = lo.materialized(place)
		if !sameType(place.typ, typ) {
			return nil, fmt.Sprintf("%s is not a %s", expr.String(), typ.name), false
		}
		return place.copy(), "", true
	case *ast.InvocationExpression:
		// A vector operation is the aggregate of its lanes (asm/verify_simd.go).
		if member, isSimd := simdMember(e); isSimd {
			return lo.simdVectorValue(member, e.Arguments, typ)
		}
		// A call to a program function returning a record or sum type is
		// inlined as an aggregate value.
		if ident, isIdent := e.Function.(*ast.Identifier); isIdent {
			if callee, known := lo.functions[ident.Value]; known {
				return lo.inlineCallValue(callee, e, typ)
			}
		}
		if _, _, isChecked := lo.checkedForm(e); isChecked {
			return lo.checkedValue(e, typ)
		}
		return nil, fmt.Sprintf("the call %s as an aggregate value", e.String()), false
	case *ast.BlockExpression:
		defer lo.enterPrimitiveScope()()
		if e.Block == nil || len(e.Block.Statements) == 0 {
			return nil, "an empty block as an aggregate value", false
		}
		stmts := e.Block.Statements
		for _, stmt := range stmts[:len(stmts)-1] {
			if reason, ok := lo.runStatement(stmt); !ok {
				return nil, reason, false
			}
		}
		last, isExpr := stmts[len(stmts)-1].(*ast.ExpressionStatement)
		if !isExpr {
			return nil, "a block that does not end in an expression", false
		}
		return lo.aggregateValue(last.Expression, typ)
	case *ast.MatchExpression:
		if whenTrue, whenFalse, isBool := boolConditional(e); isBool {
			cond, reason, ok := lo.lowerCondition(e.Scrutinee)
			if !ok {
				return nil, reason, false
			}
			if lo.concrete != nil && cond.kind == termConst {
				if cond.value&1 == 1 {
					return lo.aggregateValue(whenTrue, typ)
				}
				return lo.aggregateValue(whenFalse, typ)
			}
			var t, f *oakValue
			reason, ok = lo.forkLocals(cond,
				func() (reason string, ok bool) { t, reason, ok = lo.aggregateValue(whenTrue, typ); return },
				func() (reason string, ok bool) { f, reason, ok = lo.aggregateValue(whenFalse, typ); return })
			if !ok {
				return nil, reason, false
			}
			return mergeValues(cond, t, f), "", true
		}
		return lo.selectMatch(e, func(body ast.Expression) (*oakValue, string, bool) { return lo.aggregateValue(body, typ) })
	}
	return nil, fmt.Sprintf("%T as an aggregate value", expr), false
}

// runStatement executes one statement of a block (not its result).
func (lo *oakLowering) runStatement(stmt ast.Statement) (string, bool) {
	switch s := stmt.(type) {
	case *ast.VariableDeclaration:
		return lo.declareLocal(s)
	case *ast.AssignmentStatement:
		return lo.assignLocal(s)
	case *ast.IndexAssignmentStatement:
		return lo.assignIndexed(s)
	case *ast.WhileStatement:
		return lo.lowerWhile(s)
	case *ast.ExpressionStatement:
		if match, isMatch := s.Expression.(*ast.MatchExpression); isMatch {
			return lo.lowerConditionalStatement(match)
		}
		if reason, isAssert, ok := lo.lowerAssert(s.Expression); isAssert {
			return reason, ok
		}
		if handled, reason, ok := lo.lowerUnitCall(s.Expression); handled {
			return reason, ok
		}
		return "an expression statement before the end of a block", false
	}
	return fmt.Sprintf("%T", stmt), false
}

// unitFunction reports a function with no result: no return type, or the
// unit type `()` spelled out.
func unitFunction(fn *ast.FunctionStatement) bool {
	return fn.ReturnType == nil || typeText(fn.ReturnType) == "()"
}

// lowerUnitCall inlines a call in statement position to a function with no
// result: its statements run in the caller's scope of cells (enterCall),
// so the package state it writes is the caller's. Reports whether the
// expression was such a call.
func (lo *oakLowering) lowerUnitCall(expr ast.Expression) (handled bool, reason string, ok bool) {
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall {
		return false, "", false
	}
	if handled, reason, ok := lo.simdStore(call); handled {
		// simd.store_<shape>: lanes into a span's write log (asm/verify_simd.go).
		return true, reason, ok
	}
	ident, isIdent := call.Function.(*ast.Identifier)
	if !isIdent || call.ResolvedMethod != "" {
		return false, "", false
	}
	if spec, isAtomic := semir.LookupAtomicBuiltin(ident.Value); isAtomic {
		// An atomic in statement position: its write (a fence has none;
		// a returned value is dropped), asm/atomics.go.
		_, reason, ok := lo.lowerAtomic(spec, call, 64)
		return true, reason, ok
	}
	callee := lo.functions[ident.Value]
	if callee == nil {
		callee = lo.externs[ident.Value]
	}
	if callee != nil && callee.ExternSymbol != "" && callee.ReturnType == nil {
		_, reason, ok := lo.lowerExternCall(callee, call, 0)
		return true, reason, ok
	}
	if callee == nil || !unitFunction(callee) || callee.Body == nil {
		return false, "", false
	}
	restore, reason, ok := lo.enterCall(callee, call)
	if !ok {
		return true, reason, false
	}
	defer restore()
	if reason, ok := lo.lowerUnitBody(callee.Body); !ok {
		return true, fmt.Sprintf("a call to %s whose body contains %s", ident.Value, reason), false
	}
	return true, "", true
}

// addTrap records a trap condition under the current path condition.
func (lo *oakLowering) addTrap(t *term) {
	t = truncate(t, 1)
	if lo.path != nil {
		t = binaryTerm("and", lo.path, t)
	}
	if lo.quantifierTraps != nil && (t.kind != termConst || t.value != 0) {
		// The enumeration may stop at an earlier binder assignment's
		// answer before this one runs, so the trap alone refutes nothing:
		// it is the body's, for lowerQuantifier.
		*lo.quantifierTraps = append(*lo.quantifierTraps, t)
		return
	}
	if lo.concrete != nil {
		// A witness run: the condition is decided on the input (its
		// parameters, lengths, and elements), and so is the path it lies
		// on (a dead arm's trap is no trap).
		if lo.witnessMemo == nil {
			lo.witnessMemo = mapMemo{}
		}
		if lo.witnessMemo.eval(t, lo.concrete)&1 == 1 {
			lo.witnessTrapped = true
		}
		return
	}
	lo.traps = append(lo.traps, t)
}

// underPath narrows the path condition for the construct lowered next and
// returns the restore.
func (lo *oakLowering) underPath(cond *term) func() {
	saved := lo.path
	cond = truncate(cond, 1)
	if saved == nil {
		lo.path = cond
	} else {
		lo.path = binaryTerm("and", saved, cond)
	}
	return func() { lo.path = saved }
}

func notTerm(t *term) *term {
	if t.kind == termCmp {
		if neg := negatedCmp(truncate(t, 1)); neg != nil {
			return neg
		}
	}
	return binaryTerm("xor", truncate(t, 1), constTerm(1, 1))
}

// narrowComparison narrows an unsigned comparison (or an equality) whose
// operands, at one width, both fit a smaller natural width — parameters
// widened past their declared width, masked or one-bit values — to that
// width: the comparison's value is the same, and it is the width the Oak
// body compares at. Nil when nothing narrows.
func narrowComparison(t, left, right *term) *term {
	switch t.op {
	case "eq", "ne", "hs", "lo", "hi", "ls":
	default:
		return nil
	}
	if left.width != right.width || left.width <= 8 {
		return nil
	}
	fit := max(significantBits(left), significantBits(right))
	if fit <= 1 {
		return nil // 1/0 values: the boolean rules read the comparison
	}
	w := 8
	for w < fit {
		w *= 2
	}
	if w >= left.width {
		return nil
	}
	return &term{kind: termCmp, width: t.width, op: t.op, left: adaptWidth(left, w), right: adaptWidth(right, w)}
}

// booleanValued reports a term whose value is 0 or 1 at its width: a
// comparison, a one-bit term or a constant 0 or 1, a bitwise
// combination or conditional of such terms, a one-bit term extended.
func booleanValued(t *term, memo map[*term]bool) bool {
	if t.width == 1 {
		return true
	}
	if known, seen := memo[t]; seen {
		return known
	}
	memo[t] = false
	var is bool
	switch t.kind {
	case termConst:
		is = t.value <= 1
	case termCmp:
		is = true
	case termBinary:
		switch t.op {
		case "and":
			is = (t.right.kind == termConst && t.right.value == 1) || (t.left.kind == termConst && t.left.value == 1) || (booleanValued(t.left, memo) && booleanValued(t.right, memo))
		case "or", "xor":
			is = booleanValued(t.left, memo) && booleanValued(t.right, memo)
		}
	case termIte:
		is = booleanValued(t.left, memo) && booleanValued(t.right, memo)
	}
	memo[t] = is
	return is
}

// complementary reports whether two one-bit conditions are each other's
// negation: one the other's xor with 1, or comparisons of the same
// operands under opposite codes.
// selfComparison is the value of `t <op> t` plus one (zero: not decided
// here): the equalities and non-strict orders hold, the strict orders
// and the inequality fail.
var selfComparison = map[string]int{"eq": 2, "hs": 2, "cs": 2, "ls": 2, "ge": 2, "le": 2, "ne": 1, "lo": 1, "cc": 1, "hi": 1, "lt": 1, "gt": 1}

func complementary(a, b *term) bool {
	if a.kind == termIte && b.kind == termIte {
		// Pointwise: the same choice between complementary arms (the
		// source's `p ? x == 0 : y == z` against the path fact
		// `p ? x != 0 : y != z` the machine recorded).
		budget := sameTermBudget
		return sameTerm(a.cond, b.cond, &budget) && complementary(a.left, b.left) && complementary(a.right, b.right)
	}
	isNot := func(x, y *term) bool {
		if x.kind != termBinary || x.op != "xor" || x.right.kind != termConst || x.right.value != 1 {
			return false
		}
		budget := sameTermBudget
		return sameTerm(x.left, y, &budget)
	}
	if isNot(a, b) || isNot(b, a) {
		return true
	}
	if a.kind != termCmp || b.kind != termCmp || negatedCondition[a.op] != b.op {
		return false
	}
	budget := sameTermBudget
	return sameTerm(a.left, b.left, &budget) && sameTerm(a.right, b.right, &budget)
}

// negatedCmp is the one-bit comparison's negation as the opposite
// comparison (`lo` for `hs`, `ne` for `eq`), nil for a condition without
// one.
func negatedCmp(c *term) *term {
	neg, known := negatedCondition[c.op]
	if !known || c.kind != termCmp {
		return nil
	}
	return &term{kind: termCmp, width: 1, op: neg, left: c.left, right: c.right}
}

// lowerAssert records `assert(cond)` as a trap obligation under the
// theorem decider (docs/spec/85-discipline.md section 5: an assert is
// never elided; here the decider proves it cannot fire); under the
// assembler verifier's value/effect lowering it has no value effect.
// Trap-domain collection records it to justify excluding machine
// trap inputs; sampled agreement alone cannot justify that exclusion.
func (lo *oakLowering) lowerAssert(expr ast.Expression) (reason string, isAssert bool, ok bool) {
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall || len(call.Arguments) != 1 {
		return "", false, false
	}
	if fn, isIdent := call.Function.(*ast.Identifier); !isIdent || fn.Value != "assert" {
		return "", false, false
	}
	if !lo.trapsTracked && !lo.trapDomainTracked {
		// The assembler verifier's side: a failed assert traps, and the
		// executor drops a trapping path from its fork (a `brk` delivers
		// no result), so the equivalence is over the inputs on which the
		// assert holds and the statement itself is a no-op here — except
		// on a witness input, where a failed assert is Oak trapping on
		// that input (machineTrapsWhereOakYields).
		if lo.concrete != nil {
			cond, reason, ok := lo.lowerCondition(call.Arguments[0])
			if !ok {
				return reason, true, false
			}
			lo.addTrap(notTerm(cond)) // evaluated on the input under the path
			if lo.witnessTrapped {
				return "a failed assert on this input", true, false
			}
		} else if bodyHasLoop(call.Arguments[0], lo.functions) {
			// The loops a call in the condition runs: the machine side
			// executes the call and summarizes them, so the condition is
			// lowered for its loop events and its stores, its truth dropped.
			if _, reason, ok := lo.lowerCondition(call.Arguments[0]); !ok {
				return reason, true, false
			}
		}
		return "", true, true
	}
	cond, reason, ok := lo.lowerCondition(call.Arguments[0])
	if !ok {
		return reason, true, false
	}
	lo.addTrap(binaryTerm("xor", truncate(cond, 1), constTerm(1, 1)))
	return "", true, true
}

// valueOf lowers an expression at a type: a scalar term or an aggregate.
func (lo *oakLowering) valueOf(expr ast.Expression, typ *oakType) (*oakValue, string, bool) {
	if typ.kind == oakScalar {
		t, reason, ok := lo.lower(expr, typ.width)
		if !ok {
			return nil, reason, false
		}
		return &oakValue{typ: typ, scalar: t}, "", true
	}
	return lo.aggregateValue(expr, typ)
}

// tableAggregateLimit bounds the elements a constant table read whole
// unfolds into.
const tableAggregateLimit = 64

// tableValue reads a constant table whole, as the array of its elements:
// `next.cv = BLAKE3_IV` copies eight words, each the element term T[k]
// the asm side's load through the table's address gives
// (spanElementTerm), so the aggregate is the copy's value leaf by leaf.
func (lo *oakLowering) tableValue(ident *ast.Identifier) (*oakValue, string, bool) {
	name := ident.Value
	contract, isSpan := lo.spans[name]
	length := lo.tableLens[name]
	if !isSpan || length <= 0 {
		if count, long := lo.longArrays[name]; long {
			return nil, fmt.Sprintf("the array %s of %d elements (the verifier counts an array in 32 bits)", name, count), false
		}
		return nil, fmt.Sprintf("%s is not an aggregate local", name), false
	}
	if length > tableAggregateLimit {
		return nil, fmt.Sprintf("the table %s read whole (%d elements)", name, length), false
	}
	elem := &oakType{kind: oakScalar, width: contract.elemWidth, signed: contract.signed}
	out := &oakValue{typ: &oakType{kind: oakArray, elem: elem, length: length}}
	for k := int64(0); k < length; k++ {
		read := &ast.IndexExpression{Token: ident.Token, Left: &ast.Identifier{Token: ident.Token, Value: name}, Index: &ast.IntegerLiteral{Token: ident.Token, Value: k}}
		value, reason, ok := lo.valueOf(read, elem)
		if !ok {
			return nil, reason, false
		}
		out.elems = append(out.elems, value)
	}
	return out, "", true
}

// placeOf resolves an access chain over aggregate locals: a local, `p.f`,
// `arr[k]` with a constant index.
func (lo *oakLowering) placeOf(expr ast.Expression) (*oakValue, string, bool) {
	return lo.placeIn(expr, false)
}

// readPlace is placeOf for a read: the base may also be a call or a
// literal yielding an aggregate (the value is materialized), and an array
// element may be at a data-dependent index (a mux over the elements under
// the index, with the out-of-range trap Oak takes as an obligation). The
// value returned is not a place to write through.
func (lo *oakLowering) readPlace(expr ast.Expression) (*oakValue, string, bool) {
	return lo.placeIn(expr, true)
}

func (lo *oakLowering) placeIn(expr ast.Expression, read bool) (*oakValue, string, bool) {
	if index, isIndex := expr.(*ast.IndexExpression); isIndex && read {
		// A whole element of a record span read as a value: the span is
		// no aggregate local, so the walk below would stop at its name.
		if value, reason, handled, ok := lo.recordSpanElementValue(index); handled {
			if !ok {
				return nil, reason, false
			}
			return value, "", true
		}
	}
	switch e := expr.(type) {
	case *ast.Identifier:
		local, isLocal := lo.locals[e.Value]
		if !isLocal || local.agg == nil {
			if read && lo.declaredTables[e.Value] {
				return lo.tableValue(e)
			}
			if table, isTable := lo.constantTable(e.Value); isTable && read {
				return table, "", true
			}
			if count, long := lo.longArrays[e.Value]; long {
				return nil, fmt.Sprintf("the array %s of %d elements (the verifier counts an array in 32 bits)", e.Value, count), false
			}
			return nil, fmt.Sprintf("%s is not an aggregate local", e.Value), false
		}
		return local.agg, "", true
	case *ast.InvocationExpression, *ast.RecordLiteral, *ast.VariantExpression:
		typ, isRoot := lo.aggregateRoot(e)
		if !read || !isRoot {
			return nil, fmt.Sprintf("%s as a place", e.String()), false
		}
		return lo.aggregateValue(e, typ)
	case *ast.IndexExpression:
		if view, isView := lo.viewOf(e.Left); isView && !e.Dot {
			// A view's element: the owner's under offset + i (asm/agg_views.go).
			if !read {
				return nil, "a view element as a write place", false
			}
			owner, reason, ok := lo.viewOwner(view)
			if !ok {
				return nil, reason, false
			}
			index, reason, ok := lo.rawElementIndex(e.Index)
			if !ok {
				return nil, reason, false
			}
			return lo.elementUnderIndexTerm(owner, index, &view, false)
		}
		base, reason, ok := lo.placeIn(e.Left, read)
		if !ok {
			return nil, reason, false
		}
		if e.Dot {
			name, isName := e.Index.(*ast.Identifier)
			if !isName || base.fields == nil {
				return nil, fmt.Sprintf("the field access %s", e.String()), false
			}
			field, has := base.fields[name.Value]
			if !has {
				return nil, fmt.Sprintf("the field %s of %s", name.Value, base.typ.name), false
			}
			return field, "", true
		}
		if base.typ.kind != oakArray {
			return nil, fmt.Sprintf("an index into %s (not an array)", e.Left.String()), false
		}
		if base.span != "" {
			if !read {
				return nil, "an element of a span-backed array as a place", false
			}
			index, reason, ok := lo.elementIndex(e.Index)
			if !ok {
				return nil, reason, false
			}
			return lo.spanBackedElement(base, index)
		}
		k, isConst := lo.constantIndexValue(e.Index)
		if !isConst {
			if !read {
				return nil, "an array element at a data-dependent index", false
			}
			return lo.elementUnderIndex(base, e.Index, lo.rootIsParam(e.Left))
		}
		if k < 0 || k >= base.typ.length {
			// A constant index past the end traps wherever the read is
			// reached (125-verification.md section 3). A theorem's lowering
			// records the trap as an obligation, which refutes the theorem
			// where the read is reached, and the read takes the first
			// element, whose value no execution that reaches it uses;
			// elsewhere the lowering declines (prove/solver/lower.oak,
			// indexed_block, spells the same rule).
			if read && lo.trapsTracked && base.typ.length > 0 {
				lo.addTrap(constTerm(1, 1))
				return base.elems[0], "", true
			}
			return nil, fmt.Sprintf("the index %d past [%d]", k, base.typ.length), false
		}
		return base.elems[k], "", true
	}
	return nil, fmt.Sprintf("%T as a place", expr), false
}

// recordSpanElementShape describes a whole record element, either s[i] or
// s[i].field[j], without evaluating either index. Probing a scalar field
// must leave its operands for the scalar-place lowering.
type recordSpanElementShape struct {
	root, path             string
	outerIndex, innerIndex ast.Expression
	length                 int64 // dynamic for a span, fixed for a nested array
	typ                    *oakType
}

func (lo *oakLowering) recordElementShape(e *ast.IndexExpression) *recordSpanElementShape {
	if len(lo.recordSpans) == 0 {
		return nil
	}
	root, path, arrayIndex, at, okPath := recordSpanPathOf(e)
	if !okPath {
		return nil
	}
	arg, isRecord := lo.recordSpans[root.Value]
	if !isRecord {
		return nil
	}
	if _, isLocal := lo.locals[root.Value]; isLocal {
		return nil
	}
	if _, isLeaf := arg.leafNamed(path); isLeaf {
		return nil
	}
	elemType, okType := lo.namedType(arg.elem)
	if !okType {
		return nil
	}
	typ := elemType
	for _, field := range strings.Split(strings.TrimPrefix(path, "."), ".") {
		if field == "" {
			continue
		}
		if typ.kind != oakRecord {
			return nil
		}
		next, found := (*oakType)(nil), false
		for _, f := range typ.fields {
			if f.name == field {
				next, found = f.typ, true
				break
			}
		}
		if !found {
			return nil
		}
		typ = next
	}
	// A failed shape probe must not evaluate a source operand. Scalar
	// indices and their effects belong to the scalar-place lowering.
	result := typ
	if arrayIndex != nil {
		if typ.kind != oakArray || typ.elem == nil {
			return nil
		}
		result = typ.elem
	} else if typ.kind == oakArray {
		return nil
	}
	if result.kind == oakScalar {
		return nil
	}
	length := int64(-1)
	if arrayIndex != nil {
		length = typ.length
	}
	return &recordSpanElementShape{root.Value, path, at.Index, arrayIndex, length, result}
}

const orderedRecordStoreReason = "a record-valued store with an observable RHS before its final bounds check"

func (lo *oakLowering) sourceIntegerOp(expr ast.Expression) bool {
	_, ok := lo.inferredLocalType(expr)
	return ok
}

func (s *recordSpanElementShape) needsOrderedCheck(e *ast.IndexExpression, rhs ast.Expression, integerOp func(ast.Expression) bool) bool {
	return s != nil && !e.Dot && ast.AggregateStoreNeedsOrderedCheck(rhs, e.Index, s.length, integerOp)
}

// RecordStoreFallback reports an explicit unit whose record-span store needs
// an observable RHS before its final guard. The verifier models the inputs
// that trap but cannot distinguish a premature guard from that RHS's trap.
// An explicit unit with this shape uses its Oak implementation.
func RecordStoreFallback(fn *Function, sig *ast.FunctionStatement) string {
	if len(fn.Composites) == 0 {
		return ""
	}
	lo := &oakLowering{records: fn.Records, adts: fn.ADTs, functions: fn.Callees, globals: fn.Globals, constants: fn.Constants, primitiveScope: sourcePrimitiveScope(sig), checkedTypes: fn.CheckedTypes}
	lo.bindRecordSpans(fn, sig)
	if len(lo.recordSpans) == 0 {
		return ""
	}
	// At the first top-level store the signature is the lexical scope. A
	// nested or later store may have local bindings; the preflight has
	// not executed its surrounding statements and cannot assume those types.
	var first ast.Statement
	if block, ok := sig.Body.(*ast.BlockExpression); ok && len(block.Block.Statements) != 0 {
		first = block.Block.Statements[0]
	}
	reason := ""
	walkASTNodes(sig.Body, func(node ast.Node) {
		if s, ok := node.(*ast.IndexAssignmentStatement); ok && reason == "" {
			var integerOp func(ast.Expression) bool
			if s == first {
				integerOp = lo.sourceIntegerOp
			}
			if lo.recordElementShape(s.Target).needsOrderedCheck(s.Target, s.Value, integerOp) {
				reason = orderedRecordStoreReason
			}
		}
	})
	return reason
}

// recordSpanElementPlace lowers the indices of a whole record element.
func (lo *oakLowering) recordSpanElementPlace(e *ast.IndexExpression, storeValue ast.Expression) (span, path string, index *term, typ *oakType, reason string, handled, ok bool) {
	shape := lo.recordElementShape(e)
	if shape == nil {
		return "", "", nil, nil, "", false, false
	}
	if storeValue != nil && shape.needsOrderedCheck(e, storeValue, lo.sourceIntegerOp) {
		return "", "", nil, nil, orderedRecordStoreReason, true, false
	}
	idx, reason, okIdx := lo.elementIndex(shape.outerIndex)
	if !okIdx {
		return "", "", nil, nil, reason, true, false
	}
	span = lo.spanRoot(shape.root)
	checkTrap := lo.concrete != nil || lo.trapDomainTracked || lo.trapsTracked
	if checkTrap {
		lo.addTrap(cmpTerm("hs", idx, lo.spanLenTerm(shape.root, 32)))
		if lo.witnessTrapped {
			return "", "", nil, nil, fmt.Sprintf("an index past len(%s) on this input", shape.root), true, false
		}
	}
	if shape.innerIndex != nil {
		j, reason, okJ := lo.elementIndex(shape.innerIndex)
		if !okJ {
			return "", "", nil, nil, reason, true, false
		}
		if checkTrap {
			lo.addTrap(cmpTerm("hs", j, constTerm(uint64(shape.length), 32)))
			if lo.witnessTrapped {
				return "", "", nil, nil, fmt.Sprintf("an index past the %d elements of %s on this input", shape.length, shape.path), true, false
			}
		}
		if j.kind == termConst && int64(j.value) >= shape.length {
			return "", "", nil, nil, fmt.Sprintf("an index past the %d elements of %s", shape.length, shape.path), true, false
		}
		idx = binaryTerm("add", binaryTerm("mul", idx, constTerm(uint64(shape.length), 32)), j)
	}
	return span, shape.path, idx, shape.typ, "", true, true
}

// recordSpanElementValue reads a whole element of a record span as a
// value: the shape a body takes when it binds one to a local. The leaves
// come from the element type's own shape, each read from the memory that
// holds that field across every element, so the value agrees leaf for
// leaf with what the field accesses would have read.
func (lo *oakLowering) recordSpanElementValue(e *ast.IndexExpression) (value *oakValue, reason string, handled, ok bool) {
	span, path, idx, typ, reason, handled, okPlace := lo.recordSpanElementPlace(e, nil)
	if !handled || !okPlace {
		return nil, reason, handled, false
	}
	arg, _, isRecord := lo.recordSpanAtRoot(span)
	agg, okAgg := aggregateFrom(typ, path, func(name string, leaf *oakType) *term {
		memory, leafName, at := span+name, name, idx
		if isRecord {
			if recLeaf, okLeaf := arg.leafNamed(name); okLeaf {
				memory, leafName, at = arg.leafMemory(span, idx, recLeaf)
			}
		}
		entry := recordFieldTerm(span, at, leafName, leaf.width, lo.concrete)
		return lo.noteRead(memory, len(lo.writes[memory]), at, lo.spanReader.memoryAt(lo.writes[memory], at, entry))
	})
	if !okAgg {
		return nil, fmt.Sprintf("%s as a value", e.String()), true, false
	}
	return agg, "", true, true
}

// assignRecordSpanElement lowers `v[i] = value` and `v[i].a[j] = value`
// over a span of records where the target is a whole element: the value
// is lowered as an aggregate of the element's type and each of its
// scalar leaves written to that leaf's own memory at the element's index
// — the writer's counterpart of recordSpanElementValue, leaf for leaf.
func (lo *oakLowering) assignRecordSpanElement(s *ast.IndexAssignmentStatement) (handled bool, reason string, ok bool) {
	span, path, idx, typ, reason, handled, okPlace := lo.recordSpanElementPlace(s.Target, s.Value)
	if !handled {
		return false, "", false
	}
	if !okPlace {
		return true, reason, false
	}
	if !lo.writableSpans[span] {
		return true, fmt.Sprintf("a store through the view %s", span), false
	}
	value, reason, okValue := lo.aggregateValue(s.Value, typ)
	if !okValue {
		return true, reason, false
	}
	leaves := map[string]*term{}
	leafTerms(value, path, leaves)
	if len(leaves) == 0 {
		return true, fmt.Sprintf("%s has no scalar leaf", s.Target.String()), false
	}
	names := make([]string, 0, len(leaves))
	for name := range leaves {
		names = append(names, name)
	}
	arg, _, isRecord := lo.recordSpanAtRoot(span)
	// Match the aggregate copy's layout order, including element 9 before
	// element 10. The value was read in full before any leaf is written.
	sort.Slice(names, func(i, j int) bool {
		a, knownA := arg.leavesByName[names[i]]
		b, knownB := arg.leavesByName[names[j]]
		if knownA != knownB {
			return knownA
		}
		if knownA {
			return a < b
		}
		return names[i] < names[j]
	})
	// One write for each place. The leaves of a union's variants that
	// share a place share a memory (leafMemory), and the value at the
	// place is their terms joined (leavesByPlace): the active variant's
	// payload, the others being zero.
	type placedWrite struct {
		memory string
		at     *term
		value  *term
	}
	var writes []placedWrite
	placeOf := map[recordSpanLeafPlace]int{}
	for _, name := range names {
		memory, at := span+name, idx
		width := 0
		shared := -1
		if isRecord {
			if recLeaf, okLeaf := arg.leafNamed(name); okLeaf {
				memory, _, at = arg.leafMemory(span, idx, recLeaf)
				width = recLeaf.width
				if _, _, _, isElement := arg.arrayElementLeaf(recLeaf); !isElement {
					place := recordSpanLeafPlace{offset: recLeaf.offset, size: leafBytes(recLeaf)}
					if first, okFirst := arg.leafAt(place.offset, place.size); okFirst && first.width == recLeaf.width {
						if k, seen := placeOf[place]; seen {
							shared = k
						} else {
							placeOf[place] = len(writes)
						}
					}
				}
			}
		}
		if width == 0 {
			contract, okContract := lo.memoryContract(memory)
			if !okContract {
				return true, fmt.Sprintf("%s is no memory of the span", memory), false
			}
			width = contract.elemWidth
		}
		value := truncate(leaves[name], width)
		if shared >= 0 {
			writes[shared].value = binaryTerm("or", writes[shared].value, value)
			continue
		}
		writes = append(writes, placedWrite{memory: memory, at: at, value: value})
	}
	for _, w := range writes {
		lo.writes = appendWrite(lo.writes, w.memory, w.at, w.value, lo.path)
	}
	return true, "", true
}

// rawElementIndex retains significant high bits until the final bounds check.
// Memory terms use a 32-bit element number only after the high word is zero.
func (lo *oakLowering) rawElementIndex(expr ast.Expression) (*term, string, bool) {
	if literal, ok := expr.(*ast.IntegerLiteral); ok && !literal.Wide && literal.Value >= 0 && literal.Value < 1<<32 {
		return constTerm(uint64(literal.Value), 32), "", true
	}
	if width, signed, ok := lo.operandContract(expr); ok && !signed && width <= 32 {
		return lo.lower(expr, 32)
	}
	return lo.lower(expr, 64)
}

func (lo *oakLowering) narrowElementIndex(index *term) *term {
	if index.width > 32 {
		lo.addTrap(cmpTerm("hs", index, constTerm(1<<32, index.width)))
	}
	return truncate(index, 32)
}

func (lo *oakLowering) elementIndex(expr ast.Expression) (*term, string, bool) {
	index, reason, ok := lo.rawElementIndex(expr)
	if !ok {
		return nil, reason, false
	}
	return lo.narrowElementIndex(index), "", true
}

// Bounds use the index relative to the view. Only an admitted index is
// translated into its owner's element number. Adding the offset before the
// guard would reject the last valid elements and could wrap a large index.
func (lo *oakLowering) checkedOwnerIndex(index *term, length int64, view *aggView) *term {
	index = lo.narrowElementIndex(index)
	if view == nil {
		lo.addTrap(cmpTerm("hs", index, constTerm(uint64(length), 32)))
		return index
	}
	lo.addTrap(cmpTerm("hs", index, view.length))
	return viewIndex(*view, index)
}

// elementUnderIndex reads an array element at a symbolic index: the
// elements merged leaf by leaf under `index == k`, and the index at or past
// the length recorded as a trap obligation (the bounds check Oak keeps).
func (lo *oakLowering) elementUnderIndex(base *oakValue, indexExpr ast.Expression, paramField bool) (*oakValue, string, bool) {
	index, reason, ok := lo.rawElementIndex(indexExpr)
	if !ok {
		return nil, reason, false
	}
	return lo.elementUnderIndexTerm(base, index, nil, paramField)
}

// elementUnderIndexTerm is elementUnderIndex at an index term. A view carries
// the relative bound and owner offset;
// paramField marks an array that is a parameter's own field.
func (lo *oakLowering) elementUnderIndexTerm(base *oakValue, index *term, view *aggView, paramField bool) (*oakValue, string, bool) {
	if len(base.elems) == 0 {
		return nil, "an element of an empty array", false
	}
	index = lo.checkedOwnerIndex(index, base.typ.length, view)
	if lo.witnessTrapped {
		return nil, "an index past the array's length on this input", false
	}
	if memory, isMemory := leafMemoryOf(base.elems); paramField && isMemory && index.kind != termConst {
		// A large array whose elements are the leaf parameters of one
		// memory (a record argument's `a.at`, sixty-four words of the
		// prover's Bits) read at a symbolic index is a read of that
		// memory, as the machine side reads the argument (load): the
		// fold over its leaves was a sixty-four-way select that every
		// diagram of a loop's obligation over two of them exceeded.
		return &oakValue{typ: base.typ.elem, scalar: selectTerm(memory, index, base.typ.elem.width)}, "", true
	}
	out := base.elems[len(base.elems)-1].copy()
	for k := len(base.elems) - 2; k >= 0; k-- {
		out = mergeValues(cmpTerm("eq", index, constTerm(uint64(k), 32)), base.elems[k], out)
	}
	return out, "", true
}

// rootIsParam reports an access path (`state.block`, `a.at`) rooted at a
// parameter's own aggregate rather than a local's.
func (lo *oakLowering) rootIsParam(e ast.Expression) bool {
	for {
		switch n := e.(type) {
		case *ast.Identifier:
			local, isLocal := lo.locals[n.Value]
			return isLocal && local.param
		case *ast.IndexExpression:
			e = n.Left
		default:
			return false
		}
	}
}

// spanArrayFieldElements is the element count from which an array whose
// elements are the leaf parameters of one memory is read at a symbolic
// index as that memory (elementUnderIndexTerm, recordArrayMemory) rather
// than as a fold over the leaves.
const spanArrayFieldElements = 64

// zeroValueLeaves is the largest zero value the lowering builds, in leaves
// (zeroLeaves): 2^24, the interpreter's bound (evaluator.ZeroValueLeaves;
// docs/spec/125-verification.md section 4.3 states the number once, for
// both). The lowering builds a value leaf by leaf, a sum with the payload
// of every variant, so a type decides how much it allocates: a theorem
// that made a value of a sum with a payload of 2^64 bytes held 22 GB after
// twelve seconds and did not finish. Past the bound the lowering declines
// the theorem with the type and the bound as its reason, and the other
// deciders are still tried.
//
// A field the lowering models as a span memory (declareSpanFields) is not
// built and is not counted: its size is no cost here.
const zeroValueLeaves = 1 << 24

// leafMemoryOf reports the memory whose elements the scalars are, in
// order: `m[0]`, `m[1]`, … (spanElemName) for one m, at least
// spanArrayFieldElements of them, every one a parameter of one width.
func leafMemoryOf(elems []*oakValue) (string, bool) {
	if len(elems) < spanArrayFieldElements {
		return "", false
	}
	var memory string
	for k, elem := range elems {
		if elem == nil || elem.scalar == nil || elem.scalar.kind != termParam || elem.scalar.width != elems[0].scalar.width {
			return "", false
		}
		if k == 0 {
			bracket := strings.LastIndexByte(elem.scalar.name, '[')
			if bracket <= 0 {
				return "", false
			}
			memory = elem.scalar.name[:bracket]
			if !strings.Contains(memory, ".") {
				// An array field of a record argument (`a.at`), which the
				// machine side reads the same way (recordArrayMemory); an
				// array parameter's own elements (`block[k]` of a `block:
				// [64]u8`) the machine reads as frame slots or span
				// elements and folds, and a read of them as a memory on
				// this side alone cost BLAKE3's update its coupling.
				return "", false
			}
		}
		if elem.scalar.name != spanElemName(memory, int64(k)) {
			return "", false
		}
	}
	return memory, true
}

// recordArrayMemory is leafMemoryOf for a record argument's array field:
// the field at offset with length elements of stride bytes, each a leaf
// parameter of the field's memory (the field's prefix, `a.at`), read
// whole at size bytes.
func (x *pathExecutor) recordArrayMemory(leaves []compositeLeaf, memory string, offset, stride, length, size int64) (string, bool) {
	if length < spanArrayFieldElements || size != stride {
		return "", false
	}
	for k := int64(0); k < length; k++ {
		leaf, ok := x.recordBytes(leaves, offset+k*stride, size)
		if !ok || leaf.kind != termParam || leaf.name != spanElemName(memory, k) || leaf.width != int(size)*8 {
			return "", false
		}
	}
	return memory, true
}

// assignUnderIndex executes `arr[i] = e` at a symbolic index: the value is
// lowered once, and every element takes it under `i == k`.
func (lo *oakLowering) assignUnderIndex(base *oakValue, indexExpr ast.Expression, value ast.Expression) (string, bool) {
	index, reason, ok := lo.rawElementIndex(indexExpr)
	if !ok {
		return reason, false
	}
	return lo.assignUnderIndexTerm(base, index, nil, value)
}

// assignUnderIndexTerm is assignUnderIndex at an index term; view as in
// elementUnderIndexTerm.
func (lo *oakLowering) assignUnderIndexTerm(base *oakValue, index *term, view *aggView, value ast.Expression) (string, bool) {
	if len(base.elems) == 0 {
		return "an element of an empty array", false
	}
	fresh := base.elems[0].copy()
	if reason, ok := lo.assignPlace(fresh, value); !ok {
		return reason, false
	}
	index = lo.checkedOwnerIndex(index, base.typ.length, view)
	if lo.witnessTrapped {
		return "an index past the array's length on this input", false
	}
	for k, element := range base.elems {
		cond := cmpTerm("eq", index, constTerm(uint64(k), 32))
		leaves(fresh, element, func(f, e *oakValue) {
			e.scalar = iteTerm(truncate(cond, 1), f.scalar, e.scalar)
		})
	}
	return "", true
}

// paramAggregate builds a record or union parameter's aggregate: every
// scalar leaf the parameter term named by its access path (the executor's
// compositeLeaves spelling), a concrete value in a witness run.
func (lo *oakLowering) paramAggregate(typ *oakType, prefix string) (*oakValue, bool) {
	// Within the bound a value is built to (zeroValueLeaves): the leaves
	// and the tag domains are noted one by one. lowerTheorem declines such
	// a parameter with the reason before it binds one.
	if zeroLeaves(typ) > zeroValueLeaves {
		return nil, false
	}
	lo.recordTagDomains(typ, prefix)
	return aggregateFrom(typ, prefix, func(name string, leaf *oakType) *term {
		lo.params[name] = leaf.width
		lo.signed[name] = leaf.signed
		if value, isConcrete := lo.concrete[name]; isConcrete {
			return constTerm(value&mask(leaf.width), leaf.width)
		}
		return paramTerm(name, leaf.width)
	})
}

// recordTagDomains notes, for every union inside a parameter's type, the
// tag values its variants take (tagDomains): the equivalence is decided
// over well-typed inputs, where a tag is one of them. On a tag outside
// the variants the asm traps where the Oak match defaults through its
// last arm, and a union's payload leaves — assembled under the tag on the
// asm side (compositeLeaf.guarded), free on the Oak side — need not agree.
func (lo *oakLowering) recordTagDomains(typ *oakType, prefix string) {
	switch typ.kind {
	case oakRecord:
		for _, f := range typ.fields {
			lo.recordTagDomains(f.typ, prefix+"."+f.name)
		}
	case oakADT:
		tags := make([]int64, 0, len(typ.variants))
		for _, v := range typ.variants {
			// A variant the instance excludes is no value of it
			// (docs/spec/30-adts-patterns.md §9): its tag is outside the
			// domain, and so are the inputs its payload would hold.
			if v.excluded {
				continue
			}
			tags = append(tags, v.tag)
			if v.payload != nil {
				lo.recordTagDomains(v.payload, prefix+"."+v.name)
			}
		}
		if lo.tagDomains == nil {
			lo.tagDomains = map[string][]int64{}
		}
		lo.tagDomains[prefix+".tag"] = tags
	case oakArray:
		for k := int64(0); k < typ.length; k++ {
			lo.recordTagDomains(typ.elem, fmt.Sprintf("%s[%d]", prefix, k))
		}
	}
}

// domainCondition restricts value/effect comparisons to well-typed union
// tags and, when set, the machine-returning domain. The independent trap
// implication uses a fresh lowering with machineTrap nil.
func (lo *oakLowering) domainCondition() *term {
	var cond *term
	if lo.machineTrap != nil {
		cond = binaryTerm("xor", truncate(lo.machineTrap, 1), constTerm(1, 1))
	}
	names := make([]string, 0, len(lo.tagDomains))
	for name := range lo.tagDomains {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		var member *term
		for _, tag := range lo.tagDomains[name] {
			is := truncate(cmpTerm("eq", paramTerm(name, 32), constTerm(uint64(tag), 32)), 1)
			if member == nil {
				member = is
			} else {
				member = binaryTerm("or", member, is)
			}
		}
		if member == nil {
			// Every variant is excluded: the type has no value, and no
			// input is inside the domain.
			member = constTerm(0, 1)
		}
		if cond == nil {
			cond = member
		} else {
			cond = binaryTerm("and", cond, member)
		}
	}
	return cond
}

// inDomain reports whether a witness assignment gives every union tag one
// of its variants' values.
func (lo *oakLowering) inDomain(env map[string]uint64) bool {
	for name, tags := range lo.tagDomains {
		value, bound := env[name]
		if !bound {
			continue
		}
		member := false
		for _, tag := range tags {
			if value == uint64(tag) {
				member = true
				break
			}
		}
		if !member {
			return false
		}
	}
	return true
}

// aggregateFrom builds an aggregate value of the type from a term per
// scalar leaf, the leaves named by access path under prefix (`.f`,
// `.tag`, `.Variant.x`, `[k]`) — the names compositeLeaves and leafTerms
// use, so a value built here packs (packAggregateChunk) to the chunks it
// was read from.
func aggregateFrom(typ *oakType, prefix string, leaf func(name string, typ *oakType) *term) (*oakValue, bool) {
	switch typ.kind {
	case oakScalar:
		t := leaf(prefix, typ)
		if t == nil {
			return nil, false
		}
		return &oakValue{typ: typ, scalar: t}, true
	case oakRecord:
		out := &oakValue{typ: typ, fields: map[string]*oakValue{}}
		for _, f := range typ.fields {
			value, ok := aggregateFrom(f.typ, prefix+"."+f.name, leaf)
			if !ok {
				return nil, false
			}
			out.fields[f.name] = value
		}
		return out, true
	case oakADT:
		out := &oakValue{typ: typ, fields: map[string]*oakValue{}}
		tag, ok := aggregateFrom(&oakType{kind: oakScalar, width: 32}, prefix+".tag", leaf)
		if !ok {
			return nil, false
		}
		out.fields["tag"] = tag
		for _, v := range typ.variants {
			if v.payload != nil {
				value, ok := aggregateFrom(v.payload, prefix+"."+v.name, leaf)
				if !ok {
					return nil, false
				}
				out.fields[v.name] = value
			}
		}
		return out, true
	default:
		out := &oakValue{typ: typ}
		for k := int64(0); k < typ.length; k++ {
			value, ok := aggregateFrom(typ.elem, fmt.Sprintf("%s[%d]", prefix, k), leaf)
			if !ok {
				return nil, false
			}
			out.elems = append(out.elems, value)
		}
		return out, true
	}
}

// bindAggregateArgument binds a summarized callee's record or union
// parameter of up to two chunks from the argument registers at next
// (unpackAggregate); it reports the registers consumed.
func (x *pathExecutor) bindAggregateArgument(lo *oakLowering, param *ast.FunctionParameter, comp Composite, next, argBase int, state *symbolicState, name string) (int, string, bool) {
	paramText := typeText(param.Type)
	typ, isType := lo.oakTypeOf(param.Type)
	if len(comp.Fields) == 0 || !isType || typ.kind == oakScalar {
		return 0, fmt.Sprintf("a call to %s: parameter %s has a type without a model", name, param.Name.Value), false
	}
	leaves, _, ok := compositeLeaves(x.fn.Composites, paramText, "", 0, nil)
	if !ok {
		return 0, fmt.Sprintf("a call to %s: parameter %s (no layout)", name, param.Name.Value), false
	}
	chunks := make([]*term, (comp.Size+7)/8)
	if next+len(chunks) > argBase+8 {
		return 0, fmt.Sprintf("a call to %s with arguments beyond the registers", name), false
	}
	for k := range chunks {
		value, has := state.regs[next+k]
		if !has {
			return 0, "unbound register read", false
		}
		chunks[k] = value
	}
	value, ok := unpackAggregate(typ, leaves, chunks)
	if !ok {
		return 0, fmt.Sprintf("a call to %s: parameter %s has a leaf the layout lacks", name, param.Name.Value), false
	}
	lo.locals[param.Name.Value] = &oakLocal{agg: value}
	return len(chunks), "", true
}

// frameRecordArgument binds a summarized callee's by-reference record
// parameter to the caller's copy in its frame at addr: the record's
// 8-byte chunks read from the slots (a chunk's unstored bytes are the
// frame's unknowns) and unpacked leaf by leaf, as a by-value record's
// register chunks are (docs/spec/94-assembler.md §8, record arguments).
func (x *pathExecutor) frameRecordArgument(lo *oakLowering, param *ast.FunctionParameter, comp Composite, addr int64, state *symbolicState, name string) (string, bool) {
	paramText := typeText(param.Type)
	typ, isType := lo.oakTypeOf(param.Type)
	if len(comp.Fields) == 0 || !isType || typ.kind == oakScalar {
		return fmt.Sprintf("a call to %s: parameter %s has a type without a model", name, param.Name.Value), false
	}
	leaves, _, ok := compositeLeaves(x.fn.Composites, paramText, "", 0, nil)
	if !ok {
		return fmt.Sprintf("a call to %s: parameter %s (no layout)", name, param.Name.Value), false
	}
	if state.unknownFrom != nil && addr+comp.Size > *state.unknownFrom {
		return fmt.Sprintf("a call to %s: the record argument %s lies in the frame's unknown region", name, param.Name.Value), false
	}
	chunks := make([]*term, (comp.Size+7)/8)
	for k := range chunks {
		value, has := x.loadFrame(state, addr+int64(8*k), 8)
		if !has {
			return fmt.Sprintf("a call to %s: the record argument %s is not held in the frame", name, param.Name.Value), false
		}
		chunks[k] = value
	}
	value, ok := x.unpackFrameAggregate(state, typ, leaves, addr, chunks)
	if !ok {
		return fmt.Sprintf("a call to %s: parameter %s has a leaf the layout lacks", name, param.Name.Value), false
	}
	lo.locals[param.Name.Value] = &oakLocal{agg: value}
	return "", true
}

// unpackFrameAggregate is unpackAggregate for a record held in the frame
// at addr whose leaves may lie in a result span: such a leaf is the
// span's element read through the log, as the Oak side reads it, rather
// than the bytes of a chunk shifted back out (which the two sides' terms
// then spelled differently for one byte).
func (x *pathExecutor) unpackFrameAggregate(state *symbolicState, typ *oakType, leaves []compositeLeaf, addr int64, chunks []*term) (*oakValue, bool) {
	byName := map[string]compositeLeaf{}
	for _, leaf := range leaves {
		byName[leaf.name] = leaf
	}
	return aggregateFrom(typ, "", func(name string, leafType *oakType) *term {
		leaf, has := byName[name]
		if !has {
			return nil
		}
		if value, inSpan := x.resultSpanLoad(state, addr+leaf.offset, leafBytes(leaf)); inSpan {
			return adaptWidth(truncate(value, leaf.width), leafType.width)
		}
		k := leaf.offset / 8
		if k < 0 || int(k) >= len(chunks) {
			return nil
		}
		shifted := chunks[k]
		if shift := (leaf.offset - 8*k) * 8; shift > 0 {
			shifted = binaryTerm("shr", shifted, constTerm(uint64(shift), 64))
		}
		return adaptWidth(truncate(shifted, leaf.width), leafType.width)
	})
}

// leafBytes is what a by-reference record holds where a leaf of width bits
// stands at offset. The payloads of a union's variants share their bytes,
// so more than one of the record's leaves may stand there, each under its
// tags: the bytes are whichever the tags select, as recordBytes reads
// them. A leaf that holds the whole range gives its bits there; leaves
// inside the range are placed in it; one the range cuts through, or no
// leaf that starts at the offset, fails closed.
func (x *pathExecutor) leafBytes(leaves []compositeLeaf, offset int64, width int) (*term, bool) {
	size := (int64(width) + 7) / 8
	var value *term
	starts := false
	for _, leaf := range leaves {
		end := leaf.offset + (int64(leaf.width)+7)/8
		if end <= offset || leaf.offset >= offset+size {
			continue
		}
		t := leaf.guarded(x.leafInput(leaf.name, leaf.width), func(tag string) *term { return x.leafInput(tag, 32) })
		var placed *term
		switch {
		case leaf.offset == offset && leaf.width == width:
			placed = t
		case leaf.offset <= offset && end >= offset+size && leaf.width > width:
			if shift := (offset - leaf.offset) * 8; shift > 0 {
				t = binaryTerm("shr", t, constTerm(uint64(shift), leaf.width))
			}
			placed = truncate(t, width)
		case leaf.offset >= offset && end <= offset+size && width%8 == 0:
			placed = zeroExtend(t, width)
			if shift := (leaf.offset - offset) * 8; shift > 0 {
				placed = binaryTerm("shl", placed, constTerm(uint64(shift), width))
			}
		default:
			return nil, false
		}
		starts = starts || leaf.offset == offset
		if value == nil {
			value = placed
		} else {
			value = binaryTerm("or", value, placed)
		}
	}
	return value, value != nil && starts
}

// aggregateAtOffset builds a callee's aggregate parameter from the leaves
// of a caller's by-reference record argument at a byte offset inside it:
// every leaf of the parameter's type, at its relative offset, is the
// caller's bytes at offset plus that (leafBytes): the caller's leaf there
// under its union guards, or, where the payloads of a union's variants
// share the offset, whichever the tags select. A gap fails closed.
func (x *pathExecutor) aggregateAtOffset(lo *oakLowering, param *ast.FunctionParameter, typ *oakType, record compositeArg, offset int64) (*oakValue, string, bool) {
	relative, reason, ok := x.typeLeaves(param.Type, typ, "", 0)
	if !ok {
		return nil, reason, false
	}
	byName := map[string]compositeLeaf{}
	for _, leaf := range relative {
		byName[leaf.name] = leaf
	}
	missing := ""
	agg, built := aggregateFrom(typ, "", func(name string, leafType *oakType) *term {
		rel, has := byName[name]
		if !has {
			missing = "a leaf the layout lacks: " + name
			return nil
		}
		value, held := x.leafBytes(record.leaves, offset+rel.offset, leafType.width)
		if !held {
			missing = fmt.Sprintf("no caller leaf of width %d at offset %d", leafType.width, offset+rel.offset)
			return nil
		}
		return value
	})
	if !built {
		if missing == "" {
			missing = "a type without a model"
		}
		return nil, missing, false
	}
	return agg, "", true
}

// typeLeaves lists the scalar leaves of a parameter's type by the access
// path aggregateFrom spells (`.f`, `[k]`, nested), each at its byte offset
// from the aggregate's start: a named composite through its layout, an
// owned array by its element size.
func (x *pathExecutor) typeLeaves(syntax ast.Expression, typ *oakType, prefix string, base int64) ([]compositeLeaf, string, bool) {
	switch typ.kind {
	case oakScalar:
		return []compositeLeaf{{name: prefix, offset: base, width: typ.width, signed: typ.signed}}, "", true
	case oakArray:
		elemSyntax := syntax
		if index, isIndex := syntax.(*ast.IndexExpression); isIndex {
			elemSyntax = index.Left
		}
		var out []compositeLeaf
		stride, ok := x.typeSize(elemSyntax, typ.elem)
		if !ok {
			return nil, "an array whose element has no layout", false
		}
		for k := int64(0); k < typ.length; k++ {
			leaves, reason, ok := x.typeLeaves(elemSyntax, typ.elem, fmt.Sprintf("%s[%d]", prefix, k), base+k*stride)
			if !ok {
				return nil, reason, false
			}
			out = append(out, leaves...)
		}
		return out, "", true
	default:
		leaves, reason, ok := compositeLeaves(x.fn.Composites, typeText(syntax), prefix, base, nil)
		if !ok {
			return nil, reason, false
		}
		return leaves, "", true
	}
}

// typeSize is the byte size of a parameter type: a scalar's width, an
// array's element size times its length, a named composite's layout size.
func (x *pathExecutor) typeSize(syntax ast.Expression, typ *oakType) (int64, bool) {
	switch typ.kind {
	case oakScalar:
		return int64((typ.width + 7) / 8), true
	case oakArray:
		elemSyntax := syntax
		if index, isIndex := syntax.(*ast.IndexExpression); isIndex {
			elemSyntax = index.Left
		}
		elem, ok := x.typeSize(elemSyntax, typ.elem)
		return elem * typ.length, ok
	default:
		comp, has := x.fn.Composites[typeText(syntax)]
		if !has {
			return 0, false
		}
		return comp.Size, true
	}
}

// unpackAggregate reads an aggregate value of the type from its register
// chunks (the inverse of packAggregateChunk): each leaf is the slice of
// the chunk at its offset and width.
func unpackAggregate(typ *oakType, leaves []compositeLeaf, chunks []*term) (*oakValue, bool) {
	byName := map[string]compositeLeaf{}
	for _, leaf := range leaves {
		byName[leaf.name] = leaf
	}
	return aggregateFrom(typ, "", func(name string, leafType *oakType) *term {
		leaf, has := byName[name]
		if !has {
			return nil
		}
		k := leaf.offset / 8
		if k < 0 || int(k) >= len(chunks) {
			return nil
		}
		shifted := chunks[k]
		if shift := (leaf.offset - 8*k) * 8; shift > 0 {
			shifted = binaryTerm("shr", shifted, constTerm(uint64(shift), 64))
		}
		return adaptWidth(truncate(shifted, leaf.width), leafType.width)
	})
}

// bindAggregateParams binds every record or union parameter as an
// aggregate local of leaf parameters (the declarations must be set).
func (lo *oakLowering) bindAggregateParams(sig *ast.FunctionStatement) {
	for _, param := range sig.Parameters {
		if width, isScalar := lo.params[param.Name.Value]; isScalar && width > 0 {
			continue
		}
		if _, isSpan := lo.spans[param.Name.Value]; isSpan {
			continue
		}
		typ, ok := lo.oakTypeOf(param.Type)
		if !ok || typ.kind == oakScalar {
			continue
		}
		if agg, ok := lo.paramAggregate(typ, param.Name.Value); ok {
			if lo.locals == nil {
				lo.locals = map[string]*oakLocal{}
			}
			lo.locals[param.Name.Value] = &oakLocal{agg: agg, param: true}
		}
	}
}

// leafTerms lists an aggregate's scalar leaves by access path.
func leafTerms(v *oakValue, prefix string, into map[string]*term) {
	if v.scalar != nil {
		into[prefix] = v.scalar
		return
	}
	for name, field := range v.fields {
		leafTerms(field, prefix+"."+name, into)
	}
	for k, elem := range v.elems {
		leafTerms(elem, fmt.Sprintf("%s[%d]", prefix, k), into)
	}
}

// packAggregate lays an aggregate's leaves into register chunk 0 as the
// executor assembles a composite (chunkTerm), for a one-chunk result.
func packAggregate(v *oakValue, leaves []compositeLeaf) (*term, bool) {
	return packAggregateChunk(v, leaves, 0)
}

// packAggregateChunk packs the leaves inside register chunk k (bytes 8k
// to 8k+7) of an aggregate value, each at its offset from the chunk.
func packAggregateChunk(v *oakValue, leaves []compositeLeaf, k int64) (*term, bool) {
	terms := map[string]*term{}
	leafTerms(v, "", terms)
	tagTerm := func(name string) *term {
		if t, has := terms[name]; has {
			return adaptWidth(t, 32)
		}
		return constTerm(0, 32)
	}
	var chunk *term
	for _, leaf := range leaves {
		if leaf.offset < 8*k || leaf.offset >= 8*k+8 {
			continue
		}
		t, has := terms[leaf.name]
		if !has {
			return nil, false
		}
		placed := zeroExtend(leaf.guarded(adaptWidth(t, leaf.width), tagTerm), 64)
		if shift := (leaf.offset - 8*k) * 8; shift > 0 {
			placed = binaryTerm("shl", placed, constTerm(uint64(shift), 64))
		}
		if chunk == nil {
			chunk = placed
		} else {
			chunk = binaryTerm("or", chunk, placed)
		}
	}
	if chunk == nil {
		chunk = constTerm(0, 64)
	}
	return chunk, true
}

// mergeValues joins two values of one type leaf-wise under a condition.
func mergeValues(cond *term, whenTrue, whenFalse *oakValue) *oakValue {
	out := whenFalse.copy()
	leaves(whenTrue, out, func(t, f *oakValue) {
		if t.scalar != f.scalar {
			f.scalar = iteTerm(truncate(cond, 1), t.scalar, f.scalar)
		}
	})
	return out
}

// matchArm is one arm of a decided-by-condition match: cond selects it.
type matchArm struct {
	cond  *term
	index int
}

// matchArms walks a match's arms in order, computing each arm's condition
// — the union's tag or the scalar scrutinee equal to the pattern — binding
// a payload before visiting the arm's body, and stopping at the wildcard
// arm, which becomes the fallback. Without a wildcard the checker proved
// the arms exhaustive, so the last arm is the fallback. A scrutinee that
// folds decides statically through the same chain.
func (lo *oakLowering) matchArms(match *ast.MatchExpression, visit func(index int, body ast.Expression, bind func() string) (string, bool)) (cases []matchArm, fallback int, reason string, ok bool) {
	fallback = -1
	var place *oakValue
	var tag, scrutinee *term
	width, _, scalar := lo.operandContract(match.Scrutinee)
	if scalar && width > 0 {
		value, reason, ok := lo.lower(match.Scrutinee, width)
		if !ok {
			return nil, -1, reason, false
		}
		scrutinee = value
	} else {
		value, reason, ok := lo.readPlace(match.Scrutinee)
		if !ok {
			return nil, -1, reason, false
		}
		if value.typ.kind != oakADT {
			return nil, -1, "a match scrutinee outside the subset", false
		}
		place = value
		tag = place.fields["tag"].scalar
	}
	// bindArm installs the arm's pattern binding where the caller asks for
	// it — after the caller has restored the locals the arms fork from —
	// and unbindArm drops it when the arm is done, since a payload binder
	// belongs to its arm. Binding before the caller's restore lost the
	// payload of every match after the first in a body: the restore put
	// back the value the name held before, which for a reused binder was
	// the previous match's last arm (asm/verify.go, selectMatch).
	// bindArm reports the name it bound, or "" for an arm without a binder:
	// in the arm that name is the binder, so what the arm leaves under it is
	// not the outer local's value (selectMatch).
	bindArm := func() string { return "" }
	unbindArm := func() {}
	bindLocal := func(name string, local *oakLocal) {
		prior, had := lo.locals[name]
		priorType, hadType := lo.primitiveScope[name]
		bindArm = func() string {
			lo.locals[name] = local
			if lo.primitiveScope == nil {
				lo.primitiveScope = map[string]ast.Expression{}
			}
			// Payload and whole-value pattern bindings stay outside inferred
			// primitive authority, including when they shadow an outer name.
			lo.primitiveScope[name] = nil
			return name
		}
		unbindArm = func() {
			if hadType {
				lo.primitiveScope[name] = priorType
			} else {
				delete(lo.primitiveScope, name)
			}
			if had {
				lo.locals[name] = prior
				return
			}
			delete(lo.locals, name)
		}
	}
	taken := constTerm(0, 1)
	for i, arm := range match.Arms {
		bindArm, unbindArm = func() string { return "" }, func() {}
		var cond *term
		switch pattern := arm.Pattern.(type) {
		case *ast.VariantPattern:
			if tag == nil {
				return nil, -1, "a variant pattern over a scalar", false
			}
			variant, known := place.typ.variant(pattern.Variant.Value)
			if !known {
				return nil, -1, fmt.Sprintf("the variant %s in a pattern", pattern.Variant.Value), false
			}
			binding, isBinding := pattern.Payload.(*ast.BindingPattern)
			switch {
			case isBinding && binding.Name != nil && binding.Name.Value != "_":
				if variant.payload == nil {
					return nil, -1, "a binding on a bare variant", false
				}
				payload := place.fields[variant.name].copy()
				if payload.typ.kind == oakScalar {
					bindLocal(binding.Name.Value, &oakLocal{value: payload.scalar, width: payload.typ.width, signed: payload.typ.signed})
				} else {
					bindLocal(binding.Name.Value, &oakLocal{agg: payload})
				}
			case pattern.Payload == nil, isBinding:
			default:
				if _, isWild := pattern.Payload.(*ast.WildcardPattern); !isWild {
					return nil, -1, fmt.Sprintf("the payload pattern %s", pattern.Payload.String()), false
				}
			}
			cond = truncate(cmpTerm("eq", tag, constTerm(uint64(variant.tag), 32)), 1)
		case *ast.LiteralPattern:
			if scrutinee == nil {
				return nil, -1, "a literal pattern over a tagged union", false
			}
			lit, reason, ok := lo.lower(pattern.Value, width)
			if !ok {
				return nil, -1, reason, false
			}
			cond = truncate(cmpTerm("eq", scrutinee, lit), 1)
		case *ast.WildcardPattern:
		case *ast.BindingPattern:
			if pattern.Name != nil && pattern.Name.Value != "_" {
				if tag == nil {
					return nil, -1, "a binding pattern over a scalar", false
				}
				bindLocal(pattern.Name.Value, &oakLocal{agg: place.copy()})
			}
		default:
			return nil, -1, fmt.Sprintf("the pattern %s", arm.Pattern.String()), false
		}
		// The arm runs when its pattern matches and no earlier one did.
		armPath := notTerm(taken)
		if cond != nil {
			armPath = binaryTerm("and", armPath, cond)
			taken = binaryTerm("or", taken, cond)
		}
		restore := lo.underPath(armPath)
		reason, ok := visit(i, arm.Body, bindArm)
		unbindArm()
		restore()
		if !ok {
			return nil, -1, reason, false
		}
		if cond == nil {
			fallback = i
			break
		}
		cases = append(cases, matchArm{cond: cond, index: i})
	}
	if fallback < 0 {
		if len(cases) == 0 {
			return nil, -1, "a match without arms", false
		}
		fallback = cases[len(cases)-1].index
		cases = cases[:len(cases)-1]
	}
	return cases, fallback, "", true
}

// selectMatch lowers a match to a value: each arm's body under its
// condition, merged leaf-wise into the fallback.
func (lo *oakLowering) selectMatch(match *ast.MatchExpression, body func(ast.Expression) (*oakValue, string, bool)) (*oakValue, string, bool) {
	values := map[int]*oakValue{}
	// The scrutinee runs before every arm. Its writes belong to the
	// starting state for all arms, including an arm that binds a pattern.
	var before map[string]localSnapshot
	outcomes := map[int]map[string]localSnapshot{}
	cases, fallback, reason, ok := lo.matchArms(match, func(index int, armBody ast.Expression, bind func() string) (string, bool) {
		if index == 0 {
			before = lo.snapshotLocals()
		} else {
			lo.restoreLocals(before)
		}
		binder := bind()
		value, reason, ok := body(armBody)
		if !ok {
			return reason, false
		}
		values[index] = value
		outcomes[index] = lo.snapshotLocals()
		// The arm's binder shadows an outer local of its name for the arm
		// only: the arm cannot write the outer local, which leaves the arm
		// with the value it entered with, not the payload the name held
		// inside (docs/spec/94-assembler.md, "A pattern binder that shadows
		// a local").
		if binder != "" {
			if outer, shadowed := before[binder]; shadowed {
				outcomes[index][binder] = outer
			} else {
				delete(outcomes[index], binder)
			}
		}
		return "", true
	})
	if !ok {
		return nil, reason, false
	}
	lo.restoreLocals(before)
	for name, local := range lo.locals {
		if _, existed := before[name]; !existed {
			continue
		}
		if local.agg != nil {
			merged := outcomes[fallback][name].agg
			for i := len(cases) - 1; i >= 0; i-- {
				merged = mergeValues(cases[i].cond, outcomes[cases[i].index][name].agg, merged)
			}
			overwriteValue(local.agg, merged)
			continue
		}
		merged := outcomes[fallback][name].value
		for i := len(cases) - 1; i >= 0; i-- {
			if v := outcomes[cases[i].index][name].value; v != merged {
				merged = iteTerm(cases[i].cond, v, merged)
			}
		}
		local.value = merged
	}
	result := values[fallback]
	if result == nil {
		return nil, "", true // a statement match has only the merged locals
	}
	for i := len(cases) - 1; i >= 0; i-- {
		result = mergeValues(cases[i].cond, values[cases[i].index], result)
	}
	return result, "", true
}

// sameType is structural identity: declared records and unions by name,
// arrays by element and length, scalars by width, signedness, and numeric
// category. An array type is built afresh at each mention, so pointer
// identity would part
// `[4]u8` from `[4]u8`).
func sameType(a, b *oakType) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil || a.kind != b.kind {
		return false
	}
	switch a.kind {
	case oakScalar:
		return a.width == b.width && a.signed == b.signed && a.float == b.float
	case oakArray:
		return a.length == b.length && sameType(a.elem, b.elem)
	}
	return a.name != "" && a.name == b.name
}

// aggregateRoot reports an expression that yields an aggregate without
// being a local: a call to a program function returning a record, union,
// or array, or a typed record literal or variant. A field or element read
// off such a value is lowered from the value (readPlace).
func (lo *oakLowering) aggregateRoot(expr ast.Expression) (*oakType, bool) {
	switch e := expr.(type) {
	case *ast.InvocationExpression:
		ident, isIdent := e.Function.(*ast.Identifier)
		if !isIdent {
			return nil, false
		}
		callee, known := lo.functions[ident.Value]
		if !known || callee.ReturnType == nil {
			if _, result, isChecked := lo.checkedForm(e); isChecked {
				return lo.checkedResultType(result) // its Result[T, Overflow]
			}
			return nil, false
		}
		typ, ok := lo.oakTypeOf(callee.ReturnType)
		if !ok || typ.kind == oakScalar {
			return nil, false
		}
		return typ, true
	case *ast.RecordLiteral:
		if e.TypeName == nil {
			return nil, false
		}
		return lo.namedType(e.TypeName.Value)
	case *ast.VariantExpression:
		if e.TypeName == nil {
			return nil, false
		}
		return lo.namedType(e.TypeName.Value)
	}
	return nil, false
}

// aggregatePlaceType follows the declared shape of a field or element without
// lowering its index or materializing its base. Both can execute source effects.
func (lo *oakLowering) aggregatePlaceType(expr ast.Expression) (*oakType, bool) {
	switch e := expr.(type) {
	case *ast.Identifier:
		if view, ok := lo.views[e.Value]; ok {
			if owner, _, ok := lo.viewOwner(view); ok {
				return owner.typ, true
			}
		}
		if local := lo.locals[e.Value]; local != nil && local.agg != nil {
			return local.agg.typ, true
		}
		if typ, isTable := lo.constantTableType(e.Value); isTable {
			return typ, true
		}
	case *ast.IndexExpression:
		base, ok := lo.aggregatePlaceType(e.Left)
		if !ok {
			return nil, false
		}
		if !e.Dot && base.kind == oakArray {
			return base.elem, true
		}
		if field, named := e.Index.(*ast.Identifier); e.Dot && named {
			return base.field(field.Value)
		}
	default:
		return lo.aggregateRoot(expr)
	}
	return nil, false
}

// aggregateChain reports an access chain rooted at an aggregate local.
func (lo *oakLowering) aggregateChain(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.Identifier:
		if _, isView := lo.views[e.Value]; isView {
			return true
		}
		if _, isTable := lo.constantTableType(e.Value); isTable {
			return true
		}
		return lo.aggregateLocal(e.Value)
	case *ast.IndexExpression:
		if lo.aggregateChain(e.Left) {
			return true
		}
		_, isRoot := lo.aggregateRoot(e.Left)
		return isRoot
	}
	return false
}

// constantTableType is the array type of the program's constant table a
// name reads (Declarations.Tables), when no local, parameter, span, or view
// of that name shadows it.
func (lo *oakLowering) constantTableType(name string) (*oakType, bool) {
	table, isTable := lo.constantTables[name]
	if !isTable || len(table.Values) == 0 {
		return nil, false
	}
	if _, isLocal := lo.locals[name]; isLocal {
		return nil, false
	}
	if _, isParam := lo.params[name]; isParam {
		return nil, false
	}
	if _, isSpan := lo.spans[name]; isSpan {
		return nil, false
	}
	if _, isView := lo.views[name]; isView {
		return nil, false
	}
	elem := &oakType{kind: oakScalar, width: table.Width, signed: table.Signed}
	return &oakType{kind: oakArray, elem: elem, length: int64(len(table.Values))}, true
}

// constantTable reads a constant table (constantTableType) as the array
// of its element values, built afresh so that no write into a copy reaches
// the table.
func (lo *oakLowering) constantTable(name string) (*oakValue, bool) {
	typ, isTable := lo.constantTableType(name)
	if !isTable {
		return nil, false
	}
	out := &oakValue{typ: typ}
	for _, v := range lo.constantTables[name].Values {
		out.elems = append(out.elems, &oakValue{typ: typ.elem, scalar: constTerm(v, typ.elem.width)})
	}
	return out, true
}

// aggregateLocal reports a local holding an aggregate.
func (lo *oakLowering) aggregateLocal(name string) bool {
	local, isLocal := lo.locals[name]
	return isLocal && local.agg != nil
}

// hasAggregates reports an aggregate local in scope (the loop machinery
// carries scalars only).
func (lo *oakLowering) hasAggregates() bool {
	for _, local := range lo.locals {
		if local.agg != nil {
			return true
		}
	}
	return false
}

// declareLocal binds a declaration: a scalar at its width, or an aggregate
// from its initializer (an array without one is zero-filled, as both
// backends fill it).
func (lo *oakLowering) declareLocal(s *ast.VariableDeclaration) (string, bool) {
	// Explicit-only legacy lowering includes compiler-generated parameter
	// copies (tail recursion). Keep that existing behavior, but never widen
	// it into inferred authority: a shadow before inference blocks all later
	// inference; a shadow after inference refuses this lowering immediately.
	// These flags intentionally survive lexical scope exit and inlined calls.
	if _, exists := lo.primitiveScope[s.Name.Value]; exists {
		if s.Type == nil || lo.inferredLocalSeen {
			return "a local shadowing a source binding", false
		}
		lo.inferenceBlocked = true
	}
	if s.Type == nil {
		if lo.inferenceBlocked {
			return "an inferred local after a shadowed source binding", false
		}
		typ, ok := lo.inferredLocalType(s.Value)
		if !ok {
			return "an inferred local without an unambiguous source primitive type", false
		}
		// Preserve the source AST, including its absent annotation.
		copy := *s
		copy.Type = typ
		s = &copy
		lo.inferredLocalSeen = true
	}
	reason, ok := lo.declareTypedLocal(s)
	if ok {
		if lo.primitiveScope == nil {
			lo.primitiveScope = map[string]ast.Expression{}
		}
		lo.primitiveScope[s.Name.Value] = s.Type
	}
	return reason, ok
}

func (lo *oakLowering) declareTypedLocal(s *ast.VariableDeclaration) (string, bool) {
	if isBorrowType(s.Type) && s.Value != nil {
		return lo.declareSpanLocal(s)
	}
	typ, ok := lo.oakTypeOf(s.Type)
	if !ok {
		return fmt.Sprintf("a local of type %s", typeText(s.Type)), false
	}
	if typ.kind == oakScalar {
		if s.Value == nil {
			return "a local without both a type and an initializer", false
		}
		if text := typeText(s.Type); text == "f32" || text == "f64" {
			lo.floats[s.Name.Value] = typ.width
		} else {
			delete(lo.floats, s.Name.Value)
		}
		value, reason, ok := lo.lower(s.Value, typ.width)
		if !ok {
			return reason, false
		}
		lo.locals[s.Name.Value] = &oakLocal{value: value, width: typ.width, signed: typ.signed}
		return "", true
	}
	if typ.kind == oakArray && typ.elem != nil && typ.elem.kind == oakScalar && !typ.elem.float && typ.elem.width >= 8 && typ.length > largeArrayElements {
		// A large owned array of integer scalars is a span memory named
		// by the local, zero at entry, rather than thousands of
		// loop-carried leaves (docs/spec/94-assembler.md §9); the machine
		// side reads its frame object the same way (frameSpanAccess). An
		// initializer is the elements written in order, as the machine
		// copies them.
		name := s.Name.Value
		var init *oakValue
		if s.Value != nil {
			value, reason, ok := lo.aggregateValue(s.Value, typ)
			if !ok {
				return reason, false
			}
			init = value
		}
		delete(lo.locals, name)
		delete(lo.views, name)
		lo.spans[name] = spanContract{elemWidth: typ.elem.width, signed: typ.elem.signed}
		// Bind the source extent in the same scope as derived spans. A
		// whole-array borrow or a call forwards it just like a subview's
		// length, independent of frame padding or names in another call.
		if uint64(typ.length) > mask(32) {
			return "an owned array with an extent outside u32", false
		}
		if lo.spanOffset == nil {
			lo.spanOffset, lo.spanLen = map[string]*term{}, map[string]*term{}
		}
		delete(lo.spanAlias, name)
		delete(lo.spanOffset, name)
		lo.spanLen[name] = constTerm(uint64(typ.length), 32)
		if lo.tableLens == nil {
			lo.tableLens = map[string]int64{}
		}
		lo.tableLens[name] = typ.length
		if lo.zeroSpans == nil {
			lo.zeroSpans, lo.localSpans, lo.localSpanWidths = map[string]bool{}, map[string]bool{}, map[string]int{}
		}
		lo.zeroSpans[name], lo.localSpans[name] = true, true
		lo.localSpanWidths[name] = typ.elem.width
		lo.writableSpans[name] = true
		if lo.writes == nil {
			lo.writes = map[string][]*spanWrite{}
		}
		lo.writes[name] = []*spanWrite{{memory: zeroMemory}}
		if init != nil {
			return lo.writeLocalSpanWhole(name, typ, init)
		}
		return "", true
	}
	if (s.Name.Value == lo.returnSlot || lo.spanFieldLocals[s.Name.Value]) && typ.kind == oakRecord {
		if handled, reason, ok := lo.declareSpanFields(s, typ); handled {
			return reason, ok
		}
	}
	if s.Value == nil {
		// Value-less storage is zero (docs/spec/90-backend.md §6): an
		// array's elements, a record's fields, a sum's tag and payloads,
		// as both backends fill them.
		zero, reason, ok := zeroValueWithin(typ)
		if !ok {
			return reason, false
		}
		lo.locals[s.Name.Value] = &oakLocal{agg: zero}
		return "", true
	}
	value, reason, ok := lo.aggregateValue(s.Value, typ)
	if !ok {
		return reason, false
	}
	lo.locals[s.Name.Value] = &oakLocal{agg: value}
	return "", true
}

// declareSpanFields declares a record local whose large array fields are
// span memories `<local>.<field>`: the local the body builds in the
// result area (ResultSlot) and a frame local whose fields the backend
// named as frame objects of their own (spanFieldLocals), both declared
// value-less — zero at entry, the backend's fill (docs/spec/90-backend.md
// §6) — their elements read and written through the log where sixty-four
// loop-carried leaves each a conditional over the loop's index exceeded
// the coupling's term budget (the prover's Bits family); the other fields
// stay leaves. The machine side reads the fields the same way
// (resultSpanFields, the frame objects, frameSpanAccess).
func (lo *oakLowering) declareSpanFields(s *ast.VariableDeclaration, typ *oakType) (handled bool, reason string, ok bool) {
	var spanFields []oakField
	for _, f := range typ.fields {
		if f.typ != nil && f.typ.kind == oakArray && f.typ.elem != nil && f.typ.elem.kind == oakScalar && !f.typ.elem.float && f.typ.elem.width >= 8 && f.typ.length >= spanArrayFieldElements {
			spanFields = append(spanFields, f)
		}
	}
	if len(spanFields) == 0 || s.Value != nil {
		// An initialized slot (`next: State = state`) keeps the leaf
		// model (returnSlotValueless, the machine side's rule).
		return false, "", true
	}
	// The span fields are memories, not leaves: only the other fields are
	// built, and only they count toward zeroValueLeaves. A record that
	// holds a large byte array is what the span model is for.
	span := map[string]bool{}
	for _, f := range spanFields {
		span[f.name] = true
	}
	leaves := uint64(0)
	for _, f := range typ.fields {
		if span[f.name] {
			continue
		}
		if leaves += zeroLeaves(f.typ); leaves > zeroValueLeaves {
			return true, zeroValueTooLarge(typ), false
		}
	}
	agg := &oakValue{typ: typ, fields: map[string]*oakValue{}}
	for _, f := range typ.fields {
		if !span[f.name] {
			agg.fields[f.name] = zeroValue(f.typ)
		}
	}
	if lo.zeroSpans == nil {
		lo.zeroSpans, lo.localSpans, lo.localSpanWidths = map[string]bool{}, map[string]bool{}, map[string]int{}
	}
	if lo.tableLens == nil {
		lo.tableLens = map[string]int64{}
	}
	if lo.writes == nil {
		lo.writes = map[string][]*spanWrite{}
	}
	for _, f := range spanFields {
		name := s.Name.Value + "." + f.name
		lo.spans[name] = spanContract{elemWidth: f.typ.elem.width, signed: f.typ.elem.signed}
		lo.tableLens[name] = f.typ.length
		lo.localSpans[name] = true
		lo.localSpanWidths[name] = f.typ.elem.width
		lo.writableSpans[name] = true
		// Zero, as the backend's fill leaves the result area
		// (collapseZeroFill on the machine side).
		lo.zeroSpans[name] = true
		lo.writes[name] = []*spanWrite{{memory: zeroMemory}}
		agg.fields[f.name] = &oakValue{typ: f.typ, span: name}
	}
	lo.locals[s.Name.Value] = &oakLocal{agg: agg}
	return true, "", true
}

// assignAggregate stores a value into an aggregate local under the path:
// a span-backed field takes the value's elements in order through its
// log, every other leaf its value under the path condition.
func (lo *oakLowering) assignAggregate(target, value *oakValue) (string, bool) {
	if spanReadLeaves(value) > zeroValueLeaves {
		return "reading a value whole: " + zeroValueTooLarge(value.typ), false
	}
	value = lo.materialized(value)
	if target.span != "" {
		return lo.writeLocalSpanWhole(target.span, target.typ, value)
	}
	if target.scalar != nil {
		if value == nil || value.scalar == nil {
			return "a scalar leaf without a value", false
		}
		next := adaptWidth(value.scalar, target.typ.width)
		if lo.path != nil {
			next = iteTerm(truncate(lo.path, 1), next, target.scalar)
		}
		target.scalar = next
		return "", true
	}
	for name, field := range target.fields {
		if value == nil || value.fields[name] == nil {
			return fmt.Sprintf("the field %s without a value", name), false
		}
		if reason, ok := lo.assignAggregate(field, value.fields[name]); !ok {
			return reason, false
		}
	}
	for k, elem := range target.elems {
		if value == nil || k >= len(value.elems) {
			return fmt.Sprintf("element %d without a value", k), false
		}
		if reason, ok := lo.assignAggregate(elem, value.elems[k]); !ok {
			return reason, false
		}
	}
	return "", true
}

// materialized is the value with every span-backed array read whole:
// each element through the log at its constant index (localSpanValue's
// read), so copies, calls, and the result take the elements as values.
func (lo *oakLowering) materialized(v *oakValue) *oakValue {
	if v == nil || !v.hasSpan() {
		return v
	}
	if v.span != "" {
		contract := lo.spans[v.span]
		out := &oakValue{typ: v.typ, elems: make([]*oakValue, v.typ.length)}
		for k := int64(0); k < v.typ.length; k++ {
			index := constTerm(uint64(k), 32)
			out.elems[k] = &oakValue{typ: v.typ.elem, scalar: lo.spanReader.memoryAt(lo.writes[v.span], index, lo.spanEntry(v.span, index, contract.elemWidth))}
		}
		return out
	}
	out := &oakValue{typ: v.typ, scalar: v.scalar}
	if v.fields != nil {
		out.fields = make(map[string]*oakValue, len(v.fields))
		for name, field := range v.fields {
			out.fields[name] = lo.materialized(field)
		}
	}
	if v.elems != nil {
		out.elems = make([]*oakValue, len(v.elems))
		for k, elem := range v.elems {
			out.elems[k] = lo.materialized(elem)
		}
	}
	return out
}

// spanBackedElement reads element index of a span-backed array: the
// index trap, then the log.
func (lo *oakLowering) spanBackedElement(base *oakValue, index *term) (*oakValue, string, bool) {
	lo.addTrap(cmpTerm("hs", index, constTerm(uint64(base.typ.length), 32)))
	if lo.witnessTrapped {
		return nil, "an index past the array's length on this input", false
	}
	contract := lo.spans[base.span]
	return &oakValue{typ: base.typ.elem, scalar: lo.spanReader.memoryAt(lo.writes[base.span], index, lo.spanEntry(base.span, index, contract.elemWidth))}, "", true
}

// spanEntry is a span-backed field's element before any write: zero for
// a value-less local (the log starts at the zero marker, which memoryAt
// honors), else the unknown entry memory, the element the machine side
// reads (resultAreaChunks).
func (lo *oakLowering) spanEntry(span string, index *term, width int) *term {
	if lo.zeroSpans[span] {
		return constTerm(0, width)
	}
	return selectTerm(span, index, width)
}

// assignSpanBackedElement executes `out.at[i] = e` on a span-backed array:
// the index trap, then a write of the value at the element width under
// the path.
func (lo *oakLowering) assignSpanBackedElement(base *oakValue, indexExpr, value ast.Expression) (string, bool) {
	index, reason, ok := lo.rawElementIndex(indexExpr)
	if !ok {
		return reason, false
	}
	width := base.typ.elem.width
	v, reason, ok := lo.lower(value, width)
	if !ok {
		return reason, false
	}
	index = lo.narrowElementIndex(index)
	lo.addTrap(cmpTerm("hs", index, constTerm(uint64(base.typ.length), 32)))
	if lo.witnessTrapped {
		return "an index past the array's length on this input", false
	}
	lo.writes = appendWrite(lo.writes, base.span, index, truncate(v, width), lo.path)
	return "", true
}

// declareSpanLocal declares a span or view local over one of the
// function's spans (docs/spec/94-assembler.md §8, derived spans): `w: []T
// = v` is an alias of v (with v's own offset and length when v is
// derived), `w: []T = subslice(v, start, n)` an alias of v's root at the
// offset start (plus v's) of length n, the C helper's check a trap
// obligation. The local's reads, writes, and `len` translate to the root
// (asm/derived_spans.go). Aggregate locals use declareView; a read-only
// view of a declared constant table uses the table's root and exact length.
func (lo *oakLowering) declareSpanLocal(s *ast.VariableDeclaration) (string, bool) {
	name := s.Name.Value
	elem, writable, ok := spanShape(s.Type)
	if !ok {
		return fmt.Sprintf("a local of type %s", typeText(s.Type)), false
	}
	if handled, reason, ok := lo.declareView(s, elem); handled {
		return reason, ok // a view over an aggregate local (asm/agg_views.go)
	}
	if root, indexExpr, path, isField := elementFieldOperand(s.Value); isField {
		record, isRecordSpan := lo.recordSpans[root]
		_, shadowed := lo.locals[root]
		if !isRecordSpan || shadowed {
			return fmt.Sprintf("the span local %s over %s, which is not an unshadowed record span", name, root), false
		}
		field, isArray := record.arrayNamed(path)
		if !isArray {
			return fmt.Sprintf("the span local %s: %s is not an array field of %s's element", name, path, root), false
		}
		if int(elem)*8 != field.first.width {
			return fmt.Sprintf("the span local %s over %s with %d-bit elements where %d-bit ones are declared", name, path, field.first.width, elem*8), false
		}
		index, reason, ok := lo.elementIndex(indexExpr)
		if !ok {
			return reason, false
		}
		if lo.concrete != nil || lo.trapDomainTracked {
			lo.addTrap(cmpTerm("hs", index, lo.spanLenTerm(root, 32)))
			if lo.witnessTrapped {
				return fmt.Sprintf("the span local %s indexes past len(%s) on this input", name, root), false
			}
		}
		delete(lo.locals, name)
		delete(lo.views, name)
		lo.spans[name] = spanContract{elemWidth: field.first.width, signed: strings.HasPrefix(cellValueType(typeText(s.Type.(*ast.IndexExpression).Left)), "i")}
		if lo.spanAlias == nil {
			lo.spanAlias = map[string]string{}
		}
		if lo.spanOffset == nil {
			lo.spanOffset, lo.spanLen = map[string]*term{}, map[string]*term{}
		}
		lo.spanAlias[name] = lo.spanRoot(root) + path
		lo.spanOffset[name] = binaryTerm("mul", index, constTerm(uint64(field.length), 32))
		lo.spanLen[name] = constTerm(uint64(field.length), 32)
		return "", true
	}
	bind := func(src string, offset, length *term) (string, bool) {
		delete(lo.views, name)
		contract, isSpan := lo.spans[src]
		if _, isLocal := lo.locals[src]; isLocal || !isSpan {
			return fmt.Sprintf("the span local %s over %s, which is not a span", name, src), false
		}
		if int(elem)*8 != contract.elemWidth {
			return fmt.Sprintf("the span local %s over %s with %d-bit elements", name, src, contract.elemWidth), false
		}
		delete(lo.locals, name)
		lo.spans[name] = contract
		if lo.spanAlias == nil {
			lo.spanAlias = map[string]string{}
		}
		if lo.spanOffset == nil {
			lo.spanOffset, lo.spanLen = map[string]*term{}, map[string]*term{}
		}
		lo.spanAlias[name] = lo.spanRoot(src)
		delete(lo.spanOffset, name)
		delete(lo.spanLen, name)
		if offset != nil {
			lo.spanOffset[name] = offset
		}
		if length != nil {
			lo.spanLen[name] = length
		} else if srcLen, derived := lo.spanLen[src]; derived {
			lo.spanLen[name] = srcLen
		}
		return "", true
	}
	if src, isIdent := s.Value.(*ast.Identifier); isIdent {
		return bind(src.Value, lo.spanOffset[src.Value], nil)
	}
	if src := ast.ViewedSpan(s.Value); src != nil && !writable {
		return bind(src.Value, lo.spanOffset[src.Value], nil)
	}
	if call, isCall := s.Value.(*ast.InvocationExpression); isCall && !writable {
		// Tables are already symbolic memories on both sides. This only
		// names an alias; it grants no authority to an arbitrary pointer,
		// mutable global, or a parameter/local shadowing the table.
		if fn, isIdent := call.Function.(*ast.Identifier); isIdent && fn.Value == "view" {
			src := addressOfOperand(call)
			count, isTable := lo.tableLens[src]
			_, isParam := lo.params[src]
			_, isAlias := lo.spanAlias[src]
			if isTable && lo.declaredTables[src] && !isParam && !isAlias && count >= 0 && uint64(count) <= mask(32) {
				return bind(src, nil, constTerm(uint64(count), 32))
			}
		}
	}
	if call, isCall := s.Value.(*ast.InvocationExpression); isCall {
		// `view(&chunk)` or `span(&chunk)` over a large owned array
		// declared as a span: the local is the span whole.
		if fn, isIdent := call.Function.(*ast.Identifier); isIdent && (fn.Value == "view" || fn.Value == "span") {
			if src := addressOfOperand(call); src != "" && lo.localSpans[src] {
				return bind(src, nil, nil)
			}
		}
	}
	sub, isSub := subsliceOf(s.Value)
	if !isSub {
		return fmt.Sprintf("the span local %s from %s", name, s.Value.String()), false
	}
	if _, isSpan := lo.spans[sub.span]; !isSpan {
		return fmt.Sprintf("the span local %s over %s, which is not a span", name, sub.span), false
	}
	start, reason, ok := lo.lower(sub.start, 32)
	if !ok {
		return reason, false
	}
	count, reason, ok := lo.lower(sub.count, 32)
	if !ok {
		return reason, false
	}
	length := lo.witnessBound(sub.span) // a table whole: its declared count
	lo.addTrap(cmpTerm("hi", start, length))
	lo.addTrap(cmpTerm("hi", count, binaryTerm("sub", length, start)))
	if lo.witnessTrapped {
		return fmt.Sprintf("a subslice of %s past its length on this input", sub.span), false
	}
	return bind(sub.span, lo.spanIndex(sub.span, start), count)
}

// assignPlace stores into a place: a scalar leaf at its width, an
// aggregate by copy.
func (lo *oakLowering) assignPlace(target *oakValue, value ast.Expression) (string, bool) {
	if target.typ.kind == oakScalar {
		t, reason, ok := lo.lower(value, target.typ.width)
		if !ok {
			return reason, false
		}
		target.scalar = t
		return "", true
	}
	fresh, reason, ok := lo.aggregateValue(value, target.typ)
	if !ok {
		return reason, false
	}
	overwriteValue(target, fresh)
	return "", true
}

// loopBudget bounds the iterations a `while` may unroll.
const loopBudget = 4096

// loweringWorkBudget bounds the loop iterations one lowering runs in all,
// its inlined callees' included (oakLowering.work).
const loweringWorkBudget = 1 << 15

// witnessLoopBudget and witnessStepBudget bound a witness run — one
// concrete input through the body — far below the symbolic budgets: a
// witness is evidence, and a body chasing the fixed memory's small
// elements around a cycle (a unique table's chain) would otherwise run
// the whole unrolling budget on each of its hundreds of inputs.
const (
	witnessLoopBudget = 256
	witnessStepBudget = 1 << 13
)

// lowerBlock executes a statement body symbolically: typed local
// declarations and assignments update the locals, a `while` whose
// condition folds to a constant unrolls (a data-dependent condition is
// outside the subset), and the final expression statement is the result.
func (lo *oakLowering) lowerBlock(block *ast.BlockStatement, width int) (*term, string, bool) {
	defer lo.enterPrimitiveScope()()

	if block == nil || len(block.Statements) == 0 {
		return nil, "an empty block", false
	}
	if lo.locals == nil {
		lo.locals = map[string]*oakLocal{}
	}
	for i, stmt := range block.Statements {
		last := i == len(block.Statements)-1
		switch s := stmt.(type) {
		case *ast.ExpressionStatement:
			if !last {
				// A statement-level conditional: `c ? { x = e } | { }`.
				if match, isMatch := s.Expression.(*ast.MatchExpression); isMatch {
					if reason, ok := lo.lowerConditionalStatement(match); !ok {
						return nil, reason, false
					}
					continue
				}
				if reason, isAssert, ok := lo.lowerAssert(s.Expression); isAssert {
					if !ok {
						return nil, reason, false
					}
					continue
				}
				if handled, reason, ok := lo.lowerUnitCall(s.Expression); handled {
					if !ok {
						return nil, reason, false
					}
					continue
				}
				return nil, "an expression statement before the end of a block", false
			}
			return lo.lower(s.Expression, width)
		case *ast.VariableDeclaration:
			if reason, ok := lo.declareLocal(s); !ok {
				return nil, reason, false
			}
		case *ast.AssignmentStatement:
			if reason, ok := lo.assignLocal(s); !ok {
				return nil, reason, false
			}
		case *ast.IndexAssignmentStatement:
			if reason, ok := lo.assignIndexed(s); !ok {
				return nil, reason, false
			}
		case *ast.WhileStatement:
			if reason, ok := lo.lowerWhile(s); !ok {
				return nil, reason, false
			}
		default:
			return nil, fmt.Sprintf("%T", stmt), false
		}
	}
	return nil, "a block that does not end in an expression", false
}

// assignLocal executes `x = e`: a scalar local at its width, an aggregate
// local by copy.
func (lo *oakLowering) assignLocal(s *ast.AssignmentStatement) (string, bool) {
	local, isLocal := lo.locals[s.Name.Value]
	// Local scalars and owned aggregates are copied by snapshotLocals.
	joinedLocal := isLocal && !lo.localSpans[s.Name.Value] && (local.agg == nil || !local.agg.hasSpan())
	if lo.quantifierTraps != nil || (lo.conditionalOperand && !joinedLocal) {
		return "sequential writes or iteration under a quantifier or short-circuit guard", false
	}
	if lo.localSpans[s.Name.Value] {
		// A whole assignment to a large owned array declared as a span
		// (`a = [65]u32{…}`): every element written in order.
		contract := lo.spans[s.Name.Value]
		typ := &oakType{kind: oakArray, elem: &oakType{kind: oakScalar, width: contract.elemWidth, signed: contract.signed}, length: lo.tableLens[s.Name.Value]}
		value, reason, ok := lo.aggregateValue(s.Value, typ)
		if !ok {
			return reason, false
		}
		return lo.writeLocalSpanWhole(s.Name.Value, typ, value)
	}
	if isLocal && local.agg != nil && local.agg.hasSpan() {
		// The result record with span-backed fields: the value's elements
		// through the fields' logs, its other leaves under the path.
		value, reason, ok := lo.aggregateValue(s.Value, local.agg.typ)
		if !ok {
			return reason, false
		}
		return lo.assignAggregate(local.agg, value)
	}
	if !isLocal {
		return fmt.Sprintf("an assignment to %s (not a local)", s.Name.Value), false
	}
	if local.agg != nil {
		return lo.assignPlace(local.agg, s.Value)
	}
	value, reason, ok := lo.lower(s.Value, local.width)
	if !ok {
		return reason, false
	}
	local.value = value
	return "", true
}

// writeLocalSpanWhole writes an aggregate value's elements into a large
// owned array declared as a span, in index order, under the path.
func (lo *oakLowering) writeLocalSpanWhole(name string, typ *oakType, value *oakValue) (string, bool) {
	if value == nil || int64(len(value.elems)) != typ.length {
		return fmt.Sprintf("a value of %d elements for the array %s of %d", len(value.elems), name, typ.length), false
	}
	for k, elem := range value.elems {
		if elem == nil || elem.scalar == nil {
			return fmt.Sprintf("element %d of the array %s without a value", k, name), false
		}
		lo.writes = appendWrite(lo.writes, name, constTerm(uint64(k), 32), truncate(elem.scalar, typ.elem.width), lo.path)
	}
	return "", true
}

// localSpanValue reads a large owned array declared as a span as an
// aggregate value: each element through the log at its constant index.
func (lo *oakLowering) localSpanValue(name string) *oakValue {
	typ := lo.localSpanType(name)
	out := &oakValue{typ: typ, elems: make([]*oakValue, typ.length)}
	for k := int64(0); k < typ.length; k++ {
		index := constTerm(uint64(k), 32)
		out.elems[k] = &oakValue{typ: typ.elem, scalar: lo.spanReader.memoryAt(lo.writes[name], index, constTerm(0, typ.elem.width))}
	}
	return out
}

// localSpanType is the array type of a large owned array declared as a
// span: its elements' contract and its length.
func (lo *oakLowering) localSpanType(name string) *oakType {
	contract := lo.spans[name]
	elem := &oakType{kind: oakScalar, width: contract.elemWidth, signed: contract.signed}
	return &oakType{kind: oakArray, elem: elem, length: lo.tableLens[name]}
}

// spanReadLeaves counts the elements that reading v whole builds
// (materialized): one for each element of every span-backed array inside
// v, each read through its log. A span is how the lowering holds an array
// too large to be leaves, so reading one whole is held to the bound that
// building it would be (zeroValueLeaves). The count stops one past the
// bound, as zeroLeaves does.
func spanReadLeaves(v *oakValue) uint64 {
	if v == nil || !v.hasSpan() {
		return 0
	}
	if v.span != "" {
		return min(uint64(v.typ.length), zeroValueLeaves+1)
	}
	total := uint64(0)
	for _, field := range v.fields {
		total = min(total+spanReadLeaves(field), zeroValueLeaves+1)
	}
	for _, elem := range v.elems {
		total = min(total+spanReadLeaves(elem), zeroValueLeaves+1)
	}
	return total
}

// calleeLocalPlace recognizes a place, at any index, in a local that a
// callee declared after the innermost short-circuit guard. The callee was
// entered inside the guarded operand, and the local is neither one of its
// parameters (a borrow copies a parameter's final value back to the
// caller) nor a package cell nor span memory, so a store into it reaches
// past the operand only through the call's value, which the guard
// conditions as it does the rest of the operand. Its index's trap is an
// obligation under the guard's path like any other.
func (lo *oakLowering) calleeLocalPlace(target *ast.IndexExpression) bool {
	if target == nil || lo.scope <= lo.guardScope {
		return false
	}
	var root ast.Expression = target
	for {
		index, ok := root.(*ast.IndexExpression)
		if !ok {
			break
		}
		root = index.Left
	}
	id, ok := root.(*ast.Identifier)
	if !ok || lo.scopeParams[id.Value] || lo.localSpans[id.Value] {
		return false
	}
	local, ok := lo.locals[id.Value]
	if !ok || local.agg == nil || local.agg.hasSpan() {
		return false
	}
	if cell, isCell := lo.cells[id.Value]; isCell && cell == local {
		return false
	}
	return true
}

// joinedLocalPlace recognizes fields and constant-index elements stored entirely
// in a snapshotted local. Span-backed memory has a separate write log.
func (lo *oakLowering) joinedLocalPlace(target *ast.IndexExpression) bool {
	if target == nil {
		return false
	}
	var root ast.Expression = target
	for {
		field, ok := root.(*ast.IndexExpression)
		if !ok {
			break
		}
		if !field.Dot {
			if _, fixed := lo.constantIndexValue(field.Index); !fixed {
				return false
			}
		}
		root = field.Left
	}
	id, ok := root.(*ast.Identifier)
	if !ok {
		return false
	}
	local, ok := lo.locals[id.Value]
	return ok && !lo.localSpans[id.Value] && local.agg != nil && !local.agg.hasSpan()
}

func (lo *oakLowering) assignIndexed(s *ast.IndexAssignmentStatement) (string, bool) {
	if lo.quantifierTraps != nil || (lo.conditionalOperand && !lo.joinedLocalPlace(s.Target) && !lo.calleeLocalPlace(s.Target)) {
		return "sequential writes or iteration under a quantifier or short-circuit guard", false
	}
	if name, contract, isSpan := lo.spanAssignment(s); isSpan {
		return lo.assignSpanElement(name, contract, s)
	}
	if handled, reason, ok := lo.assignRecordSpanField(s); handled {
		return reason, ok
	}
	if index := s.Target; index != nil && !index.Dot {
		if view, isView := lo.viewOf(index.Left); isView {
			// A view's element takes the value in its owner (asm/agg_views.go).
			owner, reason, ok := lo.viewOwner(view)
			if !ok {
				return reason, false
			}
			idx, reason, ok := lo.rawElementIndex(index.Index)
			if !ok {
				return reason, false
			}
			return lo.assignUnderIndexTerm(owner, idx, &view, s.Value)
		}
	}
	if index := s.Target; index != nil && !index.Dot {
		if field, isField := index.Left.(*ast.IndexExpression); isField && field.Dot {
			// `out.at[i] = e` on the result record's span-backed field.
			if base, _, ok := lo.placeOf(index.Left); ok && base.span != "" {
				return lo.assignSpanBackedElement(base, index.Index, s.Value)
			}
		}
		if _, isConst := lo.constantIndexValue(index.Index); !isConst {
			base, reason, ok := lo.placeOf(index.Left)
			if !ok {
				return reason, false
			}
			if base.typ.kind != oakArray {
				return fmt.Sprintf("an index into %s (not an array)", index.Left.String()), false
			}
			return lo.assignUnderIndex(base, index.Index, s.Value)
		}
	}
	target, reason, ok := lo.placeOf(s.Target)
	if !ok {
		return reason, false
	}
	return lo.assignPlace(target, s.Value)
}

// lowerWhile unrolls a counted loop: the condition must fold to a
// constant before every iteration.
func (lo *oakLowering) lowerWhile(loop *ast.WhileStatement) (string, bool) {
	if lo.quantifierTraps != nil {
		return "sequential writes or iteration under a quantifier or short-circuit guard", false
	}
	form, has, reason := lo.breakForm(loop)
	if reason != "" {
		return reason, false
	}
	if has {
		// A body with `break`: the loop with the carried flag
		// (breakForm), its declaration lowered right before it. A
		// symbolic run summarizes it whether or not it is counted — the
		// machine side does too (its executor's branch handling), since
		// an unrolled iteration's break leaves the counter a select the
		// Oak side cannot count with — unless its condition is false at
		// entry. A witness run unrolls it: the flag is concrete there.
		if reason, ok := lo.declareLocal(form.decl); !ok {
			return reason, false
		}
		loop = form.loop
		if lo.concrete == nil && lo.unwinding == 0 {
			loopsBefore := len(lo.loops)
			entry, reason, ok := lo.lowerCondition(form.original)
			if !ok {
				return reason, false
			}
			if entry.kind == termConst && entry.value == 0 {
				return "", true
			}
			// The entry test lowered the condition once; the summary
			// lowers it again, and a callee's loops in it are the
			// summary's events, not the test's.
			lo.loops = lo.loops[:loopsBefore]
			return lo.loopEvent(loop)
		}
	}
	for iteration := 0; ; iteration++ {
		if iteration > loopBudget || (lo.concrete != nil && iteration > witnessLoopBudget) {
			return "a loop beyond the verifier's unrolling budget", false
		}
		loopsBefore := len(lo.loops)
		cond, reason, ok := lo.lowerCondition(loop.Condition)
		if !ok {
			return reason, false
		}
		if cond.kind != termConst {
			// Data-dependent: summarize the loop once and continue after it
			// on fresh loop-carried symbols. The test lowered the condition
			// once; the summary lowers it again, and a callee's loops in
			// it (`while b > base && rname_less(…)`, the prover's
			// fn_callees) are the summary's events, not the test's — kept,
			// the Oak side counted one loop more than the machine.
			lo.loops = lo.loops[:loopsBefore]
			if lo.unwinding > 0 {
				return lo.unwindLoop(loop, cond)
			}
			return lo.loopEvent(loop)
		}
		if cond.value == 0 {
			return "", true
		}
		forceEvent := lo.forceLoopEvents[len(lo.loops)+1]
		if iteration == 0 && lo.concrete == nil && (forceEvent || lo.summarizeCounted(loop)) {
			// A counted loop over a loop past the unrolling limit, or a
			// bottom-tested machine loop whose initial tail condition was
			// independently proved true: use the same exact induction
			// boundary on the source side.
			return lo.loopEvent(loop)
		}
		if reason, ok := lo.lowerLoopBody(loop.Body); !ok {
			return reason, false
		}
	}
}

// unwindLoop unrolls a data-dependent loop for the theorem decider, cond
// its condition on entry. Each iteration runs the body on the locals under
// its condition and keeps them otherwise (forkLocals), so a loop that has
// exited stays exited however many iterations follow: the unrolled loop is
// the loop wherever it exits within lo.unwinding iterations. The condition
// after them, under the path, goes to lo.unwound for the decider to prove
// false; a body's traps are the theorem's, each under its iteration's
// condition. A condition that folds to false ends the unrolling early.
func (lo *oakLowering) unwindLoop(loop *ast.WhileStatement, cond *term) (string, bool) {
	for k := 0; k < lo.unwinding; k++ {
		switch {
		case cond.kind == termConst && cond.value&1 == 0:
			return "", true
		case cond.kind == termConst:
			if reason, ok := lo.lowerLoopBody(loop.Body); !ok {
				return reason, false
			}
		default:
			reason, ok := lo.forkLocals(cond,
				func() (string, bool) { return lo.lowerLoopBody(loop.Body) },
				func() (string, bool) { return "", true })
			if !ok {
				return reason, false
			}
		}
		next, reason, ok := lo.lowerCondition(loop.Condition)
		if !ok {
			return reason, false
		}
		cond = next
	}
	if cond.kind == termConst && cond.value&1 == 0 {
		return "", true
	}
	running := truncate(cond, 1)
	if lo.path != nil {
		running = binaryTerm("and", lo.path, running)
	}
	lo.unwound = append(lo.unwound, running)
	return "", true
}

// countedUnrollLimit is the trip count from which a counted loop over a
// loop is summarized rather than unrolled: below it the unrolled copies
// are few and each summarizes the inner loop on its own path (a
// two-sided body whose sides read different lengths keeps two inner
// events on the machine side where the Oak side merges them into one
// before the loop); above it the copies exceed the event budget.
const countedUnrollLimit = 4

// countedTripLimit is the trip count from which any counted loop is
// summarized rather than unrolled, loop inside or not: a loop clearing
// or copying a table of two thousand words unrolls into a write log the
// decision cannot afford (and, guarded at every iteration, meets the
// path budget first), where its induction is a few steps. Sixty-four:
// above it the unrolled copies cost more than the induction (the
// interpreter's `step_binding` took five minutes unrolled, under a
// second inducted), and only a few loops of 128 and 512 trips prove
// unrolled where their coupling does not yet.
const countedTripLimit = 64

// summarizeCounted decides, at a counted loop's entry, whether the loop
// is summarized: its body holds a loop (bodyHasLoop) and its trip count —
// the bound of `i < c` or `i <= c` less the counter's value, both
// constant here — is past countedUnrollLimit. A condition of another
// shape unrolls as before.
func (lo *oakLowering) summarizeCounted(loop *ast.WhileStatement) bool {
	infix, isInfix := loop.Condition.(*ast.InfixExpression)
	if !isInfix || (infix.Operator != "<" && infix.Operator != "<=") {
		return false
	}
	left, _, okL := lo.lower(infix.Left, 32)
	right, _, okR := lo.lower(infix.Right, 32)
	if !okL || !okR || left.kind != termConst || right.kind != termConst || right.value < left.value {
		return false
	}
	trips := right.value - left.value
	if infix.Operator == "<=" {
		trips++
	}
	if lo.trapsTracked {
		// The theorem decider has no machine side to couple with: a
		// summarized loop is a law left open (the lattice laws' loops over
		// loops, `dnf_product_denotes`), so it unrolls every counted loop.
		return false
	}
	return trips > countedTripLimit || (trips > countedUnrollLimit && bodyHasLoop(loop.Body, lo.functions))
}

// summarizeCounted is the machine side's reading of the same decision at
// the decided exit branch of a recognized loop: the body holds a loop
// (loopsInside) and the flags compare the counter with its bound, both
// constant, the exit taken at or above the bound.
func (x *pathExecutor) summarizeCounted(shape loopShape, exit Instruction, state *symbolicState) bool {
	var left, right *term
	var atOrAbove bool
	switch exit.Mnemonic {
	case "b.":
		if state.flags == nil || state.flags.kind != "" || state.flags.cond != nil || state.flags.float {
			return false
		}
		left, right = state.flags.left, state.flags.right
		switch exit.Cond {
		case "hs", "cs", "ge":
			atOrAbove = true
		case "hi", "gt":
		default:
			return false
		}
	case "bgeu", "bge", "bltu", "blt":
		// RV64: `bgeu counter, bound, exit`; `bltu bound, counter, exit`.
		if len(exit.Operands) < 2 {
			return false
		}
		a, okA := exit.Operands[0].(Register)
		b, okB := exit.Operands[1].(Register)
		if !okA || !okB {
			return false
		}
		va, boundA := state.read(a)
		vb, boundB := state.read(b)
		if !boundA || !boundB {
			return false
		}
		if exit.Mnemonic == "bgeu" || exit.Mnemonic == "bge" {
			left, right, atOrAbove = va, vb, true
		} else {
			left, right = vb, va
		}
	default:
		return false
	}
	if left == nil || right == nil || left.kind != termConst || right.kind != termConst || right.value < left.value {
		return false
	}
	trips := right.value - left.value
	if !atOrAbove {
		trips++
	}
	return trips > countedTripLimit || (trips > countedUnrollLimit && x.loopsInside(shape))
}

// lowerLoopBody executes one iteration of a loop body.
func (lo *oakLowering) lowerLoopBody(body *ast.BlockStatement) (string, bool) {
	defer lo.enterPrimitiveScope()()

	lo.work++
	if lo.work > loweringWorkBudget {
		return "a loop beyond the verifier's unrolling budget (the body's loops and its callees' in all)", false
	}
	for _, stmt := range body.Statements {
		switch s := stmt.(type) {
		case *ast.AssignmentStatement:
			if reason, ok := lo.assignLocal(s); !ok {
				return reason, false
			}
		case *ast.IndexAssignmentStatement:
			if reason, ok := lo.assignIndexed(s); !ok {
				return reason, false
			}
		case *ast.WhileStatement:
			if reason, ok := lo.lowerWhile(s); !ok {
				return reason, false
			}
		case *ast.VariableDeclaration:
			// A body-local (the inner loop's counter), redeclared each iteration.
			if reason, ok := lo.declareLocal(s); !ok {
				return reason, false
			}
		case *ast.ExpressionStatement:
			match, isMatch := s.Expression.(*ast.MatchExpression)
			if !isMatch {
				if reason, isAssert, ok := lo.lowerAssert(s.Expression); isAssert {
					// A failed assert traps; the machine side's trap arm
					// leaves its body path (runBody), so the iteration is
					// compared on the inputs where the assert holds.
					if !ok {
						return reason, false
					}
					continue
				}
				if handled, reason, ok := lo.lowerUnitCall(s.Expression); handled {
					if !ok {
						return reason, false
					}
					continue
				}
				return "an expression statement in a loop body", false
			}
			if reason, ok := lo.lowerConditionalStatement(match); !ok {
				return reason, false
			}
		default:
			return fmt.Sprintf("%T in a loop body", stmt), false
		}
	}
	return "", true
}

// lowerConditionalStatement executes `cond ? { ... } | { ... }` in
// statement position: each arm runs on a snapshot of the locals, and every
// local either arm assigns becomes a select on the condition — the
// statement-level counterpart of the value-position conditional, and of a
// branch that rejoins inside an asm loop body.
func (lo *oakLowering) lowerConditionalStatement(match *ast.MatchExpression) (string, bool) {
	whenTrue, whenFalse, isBool := boolConditional(match)
	if !isBool {
		// `cond ? { ... }` with no false arm: the false path is empty.
		if single, _, ok := statementConditional(match); ok {
			whenTrue, whenFalse, isBool = single, nil, true
		}
	}
	if !isBool {
		return lo.lowerMatchStatement(match)
	}
	cond, reason, ok := lo.lowerCondition(match.Scrutinee)
	if !ok {
		return reason, false
	}
	if lo.concrete != nil && cond.kind == termConst {
		// Decided on a witness input: only the arm taken runs — the
		// other's traps and reads are not on this path, and lowering it
		// would only cost (an unrolled callee). A symbolic run keeps both
		// arms even under a folded condition: pruning there lets bodies
		// past their refusals into decisions no budget affords yet.
		if cond.value&1 == 1 {
			return lo.lowerArm(whenTrue)
		}
		return lo.lowerArm(whenFalse)
	}
	return lo.forkLocals(cond,
		func() (string, bool) { return lo.lowerArm(whenTrue) },
		func() (string, bool) { return lo.lowerArm(whenFalse) })
}

// forkLocals runs the two arms of a Bool conditional from the same locals
// — the true arm under cond, the false arm under its negation, each on a
// snapshot of the locals before — and leaves every local (a package cell
// among them) either arm assigned as a select on the condition. The
// statement conditional and the value-position conditionals (a scalar, an
// aggregate) share it: an arm's block may assign before its value, and an
// assignment that escaped the merge would stand unconditionally.
func (lo *oakLowering) forkLocals(cond *term, whenTrue, whenFalse func() (string, bool)) (string, bool) {
	before := lo.snapshotLocals()
	restore := lo.underPath(cond)
	reason, ok := whenTrue()
	restore()
	if !ok {
		return reason, false
	}
	afterTrue := lo.snapshotLocals()
	lo.restoreLocals(before)
	restore = lo.underPath(notTerm(cond))
	reason, ok = whenFalse()
	restore()
	if !ok {
		return reason, false
	}
	lo.mergeLocals(cond, afterTrue)
	return "", true
}

// mergeLocals selects, for every local both arms know, the true arm's
// outcome (afterTrue) over the false arm's (the locals as they stand).
func (lo *oakLowering) mergeLocals(cond *term, afterTrue map[string]localSnapshot) {
	for name, local := range lo.locals {
		snap, seen := afterTrue[name]
		if !seen {
			continue
		}
		if local.agg != nil {
			// Merge leaf-wise: each scalar leaf a select on the condition.
			leaves(snap.agg, local.agg, func(t, f *oakValue) {
				if t.scalar != f.scalar {
					f.scalar = iteTerm(truncate(cond, 1), t.scalar, f.scalar)
				}
			})
			continue
		}
		if snap.value != local.value {
			local.value = iteTerm(truncate(cond, 1), snap.value, local.value)
		}
	}
}

// lowerMatchStatement executes a statement-position match: every arm runs
// on a copy of the locals before it, and the locals after the match are
// the arms' outcomes selected by the arms' conditions, the fallback arm
// standing for every remaining value.
func (lo *oakLowering) lowerMatchStatement(match *ast.MatchExpression) (string, bool) {
	_, reason, ok := lo.selectMatch(match, func(body ast.Expression) (*oakValue, string, bool) {
		reason, ok := lo.lowerArm(body)
		return nil, reason, ok
	})
	return reason, ok
}

// statementConditional recognizes a Bool conditional with a true arm and an
// optional false arm (`cond ? a` leaves it nil), the statement forms the
// parser's sugar produces; boolConditional needs both arms.
func statementConditional(match *ast.MatchExpression) (whenTrue, whenFalse ast.Expression, ok bool) {
	if match.Scrutinee == nil || len(match.Arms) == 0 || len(match.Arms) > 2 {
		return nil, nil, false
	}
	for i, arm := range match.Arms {
		switch pattern := arm.Pattern.(type) {
		case *ast.LiteralPattern:
			lit, isBool := pattern.Value.(*ast.Boolean)
			if !isBool {
				return nil, nil, false
			}
			if lit.Value {
				whenTrue = arm.Body
			} else {
				whenFalse = arm.Body
			}
		case *ast.WildcardPattern:
			if i != 1 {
				return nil, nil, false
			}
			whenFalse = arm.Body
		default:
			return nil, nil, false
		}
	}
	return whenTrue, whenFalse, whenTrue != nil
}

// lowerArm executes a conditional arm as statements: a block of
// assignments (possibly empty), nothing, or a chained conditional
// (`c1 ? { … } | c2 ? { … } | { … }`).
func (lo *oakLowering) lowerArm(arm ast.Expression) (string, bool) {
	if arm == nil {
		return "", true
	}
	if chained, isMatch := arm.(*ast.MatchExpression); isMatch {
		return lo.lowerConditionalStatement(chained)
	}
	block, isBlock := arm.(*ast.BlockExpression)
	if !isBlock {
		return "a conditional arm in statement position that is not a block", false
	}
	if block.Block == nil {
		return "", true
	}
	return lo.lowerLoopBody(block.Block)
}

// localSnapshot is a local's value at a program point: the scalar term, or
// a deep copy of the aggregate.
type localSnapshot struct {
	value *term
	agg   *oakValue
}

func (lo *oakLowering) snapshotLocals() map[string]localSnapshot {
	out := make(map[string]localSnapshot, len(lo.locals))
	for name, local := range lo.locals {
		out[name] = localSnapshot{value: local.value, agg: local.agg.copy()}
	}
	return out
}

func (lo *oakLowering) restoreLocals(values map[string]localSnapshot) {
	for name, snap := range values {
		local := lo.locals[name]
		local.value = snap.value
		if snap.agg != nil {
			overwriteValue(local.agg, snap.agg)
		}
	}
}

// scalarType reads a local's declared fixed-width integer type.
func scalarType(expr ast.Expression) (width int, signed bool, ok bool) {
	return contractBits(expr)
}

type spanContract struct {
	elemWidth int
	signed    bool
	float     bool // f32/f64 elements: an element read is a float of elemWidth
}

// spanElement recognizes v[k] over a span parameter with a constant index
// (a literal, or a primitive constructor over one: v[u32(1)]).
func (lo *oakLowering) spanElement(expr ast.Expression) (name string, contract spanContract, ok bool) {
	index, isIndex := expr.(*ast.IndexExpression)
	if !isIndex || index.Dot {
		return "", spanContract{}, false
	}
	ident, isIdent := index.Left.(*ast.Identifier)
	if !isIdent {
		return "", spanContract{}, false
	}
	contract, isSpan := lo.spans[ident.Value]
	if !isSpan {
		return "", spanContract{}, false
	}
	k, isConst := lo.constantIndexValue(index.Index)
	if !isConst || k < 0 || k >= 1<<32 {
		return "", spanContract{}, false
	}
	return spanElemName(lo.spanRoot(ident.Value), k), contract, true
}

// spanRoot is the caller's span an inlined callee's span parameter
// stands for, or the name itself.
func (lo *oakLowering) spanRoot(name string) string {
	if root, aliased := lo.spanAlias[name]; aliased {
		return root
	}
	return name
}

// spanElementTerm lowers v[e] over a span parameter with any index
// expression: a constant index is the element parameter, a symbolic one a
// select (the loop-carried counter of a data-dependent loop).
func (lo *oakLowering) spanElementTerm(index *ast.IndexExpression) (*term, spanContract, string, bool) {
	if name, contract, isConst := lo.spanElement(index); isConst && lo.spanOffset[index.Left.(*ast.Identifier).Value] == nil {
		span := lo.spanRoot(index.Left.(*ast.Identifier).Value)
		_, k, _ := elementParam(name)
		entry := paramTerm(name, contract.elemWidth)
		if lo.zeroSpans[span] {
			entry = constTerm(0, contract.elemWidth)
		} else if lo.concrete != nil {
			entry = constTerm(witnessElement(lo.concrete, span, k, contract.elemWidth), contract.elemWidth)
		}
		if lo.concrete != nil || lo.trapDomainTracked {
			// Bounds belong to the source, including zero-filled spans.
			lo.addTrap(cmpTerm("hs", constTerm(k, 32), lo.witnessBound(index.Left.(*ast.Identifier).Value)))
			if lo.witnessTrapped {
				return nil, contract, fmt.Sprintf("an index past len(%s) on this input", span), false
			}
		}
		return lo.noteRead(span, len(lo.writes[span]), constTerm(k, 32), lo.spanReader.memoryAt(lo.writes[span], constTerm(k, 32), entry)), contract, "", true
	}
	ident, isIdent := index.Left.(*ast.Identifier)
	if !isIdent || index.Dot {
		return nil, spanContract{}, "an index that is not into a span parameter", false
	}
	contract, isSpan := lo.spans[ident.Value]
	if !isSpan {
		return nil, spanContract{}, fmt.Sprintf("an index into %s (not a span parameter)", ident.Value), false
	}
	idx, reason, ok := lo.elementIndex(index.Index)
	if !ok {
		return nil, spanContract{}, reason, false
	}
	if lo.concrete != nil || lo.trapDomainTracked {
		// Past the span's own length (a derived span's, when derived):
		// Oak traps on this input, which the witness run notes (addTrap)
		// under the path; the value then stands in for nothing.
		lo.addTrap(cmpTerm("hs", idx, lo.witnessBound(ident.Value)))
		if lo.witnessTrapped {
			return nil, spanContract{}, fmt.Sprintf("an index past len(%s) on this input", ident.Value), false
		}
	}
	idx = lo.spanIndex(ident.Value, idx) // a derived span: start + i in the root
	span := lo.spanRoot(ident.Value)
	if lo.concrete != nil && idx.kind == termConst {
		return lo.noteRead(span, len(lo.writes[span]), idx, lo.spanReader.memoryAt(lo.writes[span], idx, constTerm(witnessElement(lo.concrete, span, idx.value, contract.elemWidth), contract.elemWidth))), contract, "", true
	}
	entry := selectTerm(span, idx, contract.elemWidth)
	if lo.zeroSpans[span] {
		entry = constTerm(0, contract.elemWidth)
	}
	if !lo.trapsTracked {
		// The asm verifier's side: reads split over a conditional in the
		// index, as the machine's branches read (selectSplit). The theorem
		// decider keeps the read whole, as its Oak twin builds it.
		entry = selectSplit(span, idx, contract.elemWidth, 0)
	}
	return lo.noteRead(span, len(lo.writes[span]), idx, lo.spanReader.memoryAt(lo.writes[span], idx, entry)), contract, "", true
}

// selectSplit builds a span read at an index holding a conditional by
// splitting the read over the conditional: v[x + (c ? a : b)] is
// c ? v[x + a] : v[x + b]. The native backend lowers a value-position
// conditional as branches, so the machine reads at each branch's own
// index; the split gives the Oak side the same reads — the same canonical
// index bits share one abstraction in the blaster — where one read at a
// conditional index would stand apart from both and leave the equality to
// the consistency constraint. Bounded in depth against a chain of
// conditionals.
func selectSplit(span string, index *term, width int, depth int) *term {
	if depth < 3 {
		if c, a, b, ok := hoistIte(index); ok {
			return iteTerm(c, selectSplit(span, a, width, depth+1), selectSplit(span, b, width, depth+1))
		}
	}
	return selectTerm(span, index, width)
}

// hoistIte rewrites a term whose top is a conditional, or a binary
// operation over a conditional operand, into the conditional over the
// operation applied to each branch.
func hoistIte(t *term) (cond, left, right *term, ok bool) {
	switch t.kind {
	case termIte:
		return t.cond, t.left, t.right, true
	case termBinary:
		if c, a, b, ok := hoistIte(t.right); ok {
			return c, binaryTerm(t.op, t.left, a), binaryTerm(t.op, t.left, b), true
		}
		if c, a, b, ok := hoistIte(t.left); ok {
			return c, binaryTerm(t.op, a, t.right), binaryTerm(t.op, b, t.right), true
		}
	}
	return nil, nil, nil, false
}

// constantIndexValue reads a constant index: a literal, a primitive
// constructor over one, or a local whose value has folded to a constant
// (the counter of an unrolled loop).
func (lo *oakLowering) constantIndexValue(expr ast.Expression) (int64, bool) {
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		return e.Value, true
	case *ast.InfixExpression:
		// A sum, product, or difference of two literals converted to one
		// unsigned type (`u32(0) + u32(3)`, an inlined helper's constant
		// offsets; `u32(32) - u32(7)`, an inlined rotate's count) folds
		// when the result fits the type, as the extents checker folds it;
		// a wrapping `u8(200) + u8(100)` or `u32(1) - u32(2)` is lowered
		// as the operation.
		if e.Operator != "+" && e.Operator != "*" && e.Operator != "-" {
			return 0, false
		}
		typeName := ""
		for _, side := range []ast.Expression{e.Left, e.Right} {
			call, isCall := side.(*ast.InvocationExpression)
			if !isCall || len(call.Arguments) != 1 {
				return 0, false
			}
			conv, isIdent := call.Function.(*ast.Identifier)
			if !isIdent || (typeName != "" && conv.Value != typeName) {
				return 0, false
			}
			typeName = conv.Value
		}
		width := map[string]int{"u8": 8, "u16": 16, "u32": 32, "u64": 64}[typeName]
		if width == 0 {
			return 0, false
		}
		left, leftConst := lo.constantIndexValue(e.Left)
		right, rightConst := lo.constantIndexValue(e.Right)
		if !leftConst || !rightConst || left < 0 || right < 0 {
			return 0, false
		}
		var value uint64
		switch e.Operator {
		case "+":
			value = uint64(left) + uint64(right)
		case "-":
			if left < right {
				return 0, false
			}
			value = uint64(left - right)
		default:
			if right != 0 && uint64(left) > ^uint64(0)/uint64(right) {
				return 0, false
			}
			value = uint64(left) * uint64(right)
		}
		if width < 64 && value >= uint64(1)<<uint(width) || value >= 1<<32 {
			return 0, false
		}
		return int64(value), true
	case *ast.Identifier:
		if local, isLocal := lo.locals[e.Value]; isLocal {
			if local.value != nil && local.value.kind == termConst {
				return int64(local.value.value), true
			}
			return 0, false
		}
		if _, isParam := lo.params[e.Value]; !isParam {
			if value, w, ok := lo.constantValue(e.Value, 64); ok && w <= 64 {
				return int64(value), true
			}
		}
	case *ast.InvocationExpression:
		if ident, isIdent := e.Function.(*ast.Identifier); isIdent && len(e.Arguments) == 1 && !lo.refinementCall(e) {
			switch ident.Value {
			case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64":
				return lo.constantIndexValue(e.Arguments[0])
			}
		}
	}
	return 0, false
}

// inlineCall lowers a call to a program function: the arguments at the
// callee's parameter widths in the caller's scope, then the callee's body
// at its return width with its parameters bound as locals, the result
// adapted to the context by the callee's signedness. Methods, generics,
// foreign and definition-less functions, non-scalar parameters or results,
// and recursion fail closed.
func (lo *oakLowering) inlineCall(callee *ast.FunctionStatement, call *ast.InvocationExpression, width int) (*term, string, bool) {
	name := callee.Name.Value
	if callee.ExternSymbol != "" {
		return lo.lowerExternCall(callee, call, width)
	}
	if callee.ReturnType == nil {
		return nil, fmt.Sprintf("a call to %s, which returns nothing", name), false
	}
	resultWidth, resultSigned, ok := contractBits(callee.ReturnType)
	if !ok {
		return nil, fmt.Sprintf("a call to %s returning %s in scalar position", name, typeText(callee.ReturnType)), false
	}
	restore, reason, ok := lo.enterCall(callee, call)
	if !ok {
		return nil, reason, false
	}
	defer restore()
	if args, eligible := lo.callApplicationArguments(callee); eligible {
		result := applyTerm(callApplicationName(name, ""), resultWidth, args...)
		if resultWidth < width {
			return extendTerm(result, resultWidth, width, resultSigned), "", true
		}
		return truncate(result, width), "", true
	}
	// A tail-recursive callee is the loop it compiles to
	// (docs/spec/85-discipline.md), over its parameters as locals.
	body := callee.Body
	if loop, isTail := tailRecursionAsLoop(callee, body); isTail {
		body = loop
	}
	result, reason, ok := lo.lower(body, resultWidth)
	if !ok {
		return nil, fmt.Sprintf("a call to %s whose body contains %s", name, reason), false
	}
	if resultWidth < width {
		return extendTerm(result, resultWidth, width, resultSigned), "", true
	}
	return truncate(result, width), "", true
}

// lowerExternCall lowers a call to an extern binding (`name: (…): c.T
// effects { Host.… } = c.extern("symbol")`, docs/spec/92-ffi.md): the
// result is a fresh parameter of the result's width, named by the
// symbol, the outermost inlined callee's call line and the call's
// sequence within it (`extern:symbol@line#k`), and the call has no
// effect on Oak memory. The gate is the declared effect row: every
// effect in the `Host` namespace and no writable span parameter, so the
// call's effects are the host's alone. Both sides of the verifier lower
// the same callee Oak body (a caller's inline, a call summary), so the
// names agree and the proof is relative to the extern behaving alike on
// both — as it is relative to the callee's Oak body. The arguments are
// lowered for their traps (a subslice past its span, an element read);
// their values do not reach the result, which the extern alone decides.
// An extern outside the gate leaves the body trusted, as before.
func (lo *oakLowering) lowerExternCall(callee *ast.FunctionStatement, call *ast.InvocationExpression, width int) (*term, string, bool) {
	if lo.quantifierTraps != nil || lo.conditionalOperand {
		return nil, "an external call under a quantifier or short-circuit guard", false
	}
	name := callee.Name.Value
	if !callee.EffectsDeclared {
		return nil, fmt.Sprintf("a call to the extern %s without a declared effect row", name), false
	}
	for _, effect := range callee.Effects {
		if effect.Namespace != "Host" {
			return nil, fmt.Sprintf("a call to the extern %s with the effect %s (outside the host)", name, effect.String()), false
		}
	}
	for _, param := range callee.Parameters {
		if isWritableSpan(param.Type) {
			return nil, fmt.Sprintf("a call to the extern %s, which takes the writable span %s", name, param.Name.Value), false
		}
	}
	// The arguments are the type checker's business (`c.span_of(v)`
	// stands for two C parameters, the pointer and the count); here each
	// is lowered for its traps alone.
	for _, arg := range call.Arguments {
		if reason, ok := lo.lowerExternArgument(arg); !ok {
			return nil, fmt.Sprintf("a call to the extern %s whose argument contains %s", name, reason), false
		}
	}
	if callee.ReturnType == nil {
		return nil, "", true
	}
	resultWidth, ok := cScalarWidth(typeText(callee.ReturnType))
	if !ok {
		return nil, fmt.Sprintf("a call to the extern %s returning %s", name, typeText(callee.ReturnType)), false
	}
	symbol := fmt.Sprintf("extern:%s@%d#%d", callee.ExternSymbol, lo.externSite, lo.externSeq)
	lo.externSeq++
	lo.fresh[symbol] = resultWidth
	return adaptWidth(paramTerm(symbol, resultWidth), width), "", true
}

// lowerExternArgument lowers an extern call's argument for its traps: a
// `c.*` conversion or `c.span_of` wraps the Oak value; a subslice records
// its bounds against its span; a name, a literal or a view of a local
// traps on nothing; any other expression lowers as a scalar.
func (lo *oakLowering) lowerExternArgument(arg ast.Expression) (string, bool) {
	if call, isCall := arg.(*ast.InvocationExpression); isCall {
		if _, isLibrary := call.LibraryMember("c"); isLibrary && len(call.Arguments) == 1 {
			return lo.lowerExternArgument(call.Arguments[0])
		}
		if sub, isSub := subsliceOf(arg); isSub {
			if _, isSpan := lo.spans[sub.span]; !isSpan {
				return fmt.Sprintf("a subslice of %s, which is not a span", sub.span), false
			}
			start, reason, ok := lo.lower(sub.start, 32)
			if !ok {
				return reason, false
			}
			count, reason, ok := lo.lower(sub.count, 32)
			if !ok {
				return reason, false
			}
			length := lo.witnessBound(sub.span) // a table whole: its declared count
			lo.addTrap(cmpTerm("hi", start, length))
			lo.addTrap(cmpTerm("hi", count, binaryTerm("sub", length, start)))
			if lo.witnessTrapped {
				return fmt.Sprintf("a subslice of %s past its length on this input", sub.span), false
			}
			return "", true
		}
		if fn, isIdent := call.Function.(*ast.Identifier); isIdent && fn.Value == "view" && len(call.Arguments) == 1 {
			return "", true
		}
	}
	switch arg.(type) {
	case *ast.Identifier, *ast.IntegerLiteral, *ast.StringLiteral:
		return "", true
	}
	_, reason, ok := lo.lower(arg, 64)
	return reason, ok
}

// cScalarWidth is the width of a `c.*` integer type an extern returns
// (docs/spec/92-ffi.md section 2.2).
func cScalarWidth(typeName string) (int, bool) {
	switch strings.TrimPrefix(typeName, "c.") {
	case "Int64", "UInt64", "Size", "SSize", "Long", "ULong", "Ptr", "IntPtr", "UIntPtr":
		return 64, true
	case "Int32", "UInt32", "Int", "UInt":
		return 32, true
	case "Int16", "UInt16", "Short", "UShort":
		return 16, true
	case "Int8", "UInt8", "Char", "UChar", "Bool":
		return 8, true
	}
	return 0, false
}

// describe spells a type for a message: its name, or its shape.
func (t *oakType) describe() string {
	if t == nil {
		return "nothing"
	}
	if t.name != "" {
		return t.name
	}
	switch t.kind {
	case oakArray:
		return fmt.Sprintf("[%d]%s", t.length, t.elem.describe())
	case oakScalar:
		return fmt.Sprintf("a %d-bit scalar", t.width)
	}
	return "an aggregate"
}

// inlineCallValue inlines a call whose result is an aggregate
// (docs/spec/125-verification.md section 3): the body as an aggregate value,
// the arms of its matches merged leaf by leaf.
func (lo *oakLowering) inlineCallValue(callee *ast.FunctionStatement, call *ast.InvocationExpression, typ *oakType) (*oakValue, string, bool) {
	name := callee.Name.Value
	if callee.ReturnType == nil {
		return nil, fmt.Sprintf("a call to %s, which returns nothing", name), false
	}
	returned, ok := lo.oakTypeOf(callee.ReturnType)
	if !ok || !sameType(returned, typ) {
		return nil, fmt.Sprintf("a call to %s returning %s where %s is expected", name, typeText(callee.ReturnType), typ.describe()), false
	}
	restore, reason, ok := lo.enterCall(callee, call)
	if !ok {
		return nil, reason, false
	}
	defer restore()
	if args, eligible := lo.callApplicationArguments(callee); eligible {
		value, built := callApplicationValue(name, typ, args)
		if !built {
			return nil, fmt.Sprintf("a call to %s returning an application value without a complete shape", name), false
		}
		return value, "", true
	}
	value, reason, ok := lo.aggregateValue(callee.Body, typ)
	if !ok {
		return nil, fmt.Sprintf("a call to %s whose body contains %s", name, reason), false
	}
	return value, "", true
}

// enterCall binds a callee's parameters to the call's arguments as the
// callee's locals — scalars by value, records and sum types by value
// (a copy), a span or view of a caller's aggregate array as an alias, so
// the callee's writes through it reach the caller — and returns the
// function that restores the caller's scope.
func (lo *oakLowering) enterCall(callee *ast.FunctionStatement, call *ast.InvocationExpression) (func(), string, bool) {
	name := callee.Name.Value
	if callee.Receiver != nil || len(callee.TypeParams) != 0 || callee.Body == nil || callee.ExternSymbol != "" {
		return nil, fmt.Sprintf("a call to %s (a method, generic, foreign, or definition-less function)", name), false
	}
	if len(call.Arguments) != len(callee.Parameters) {
		return nil, fmt.Sprintf("a call to %s with %d arguments", name, len(call.Arguments)), false
	}
	if lo.inlining[name] {
		return nil, fmt.Sprintf("a recursive call to %s", name), false
	}
	if len(lo.inlining) == 0 {
		// The outermost inlined callee: the extern results met inside it
		// are named by this call's line, as the machine side names them
		// by the `bl`'s line when it summarizes the same callee.
		lo.externSite, lo.externSeq = call.Token.Line, 0
		// A fence met inside is this call's (asm/ordering.go).
		lo.fenceCalls++
		lo.fenceCall, lo.fenceCallee = lo.fenceCalls, name
	}
	bound := map[string]*oakLocal{}
	calleeFloats := map[string]int{}
	calleeSpans := map[string]spanContract{}
	calleeRecordSpans := map[string]recordSpanArg{}
	calleeAlias := map[string]string{}
	calleeOffset := map[string]*term{}
	calleeLen := map[string]*term{}
	// The program's constant tables are in scope for the callee as they
	// are for the caller (`sum_view(view(&TABLE))` inside a callee).
	for table := range lo.tableLens {
		if contract, isSpan := lo.spans[table]; isSpan {
			calleeSpans[table] = contract
		}
	}
	calleeViews := map[string]aggView{}
	// A span or view parameter borrows a caller's array: the callee works
	// on a copy and, since the conditional lowering re-points locals at
	// copies, the final contents are written back leaf by leaf on return.
	type borrow struct {
		param string
		owner *oakValue
	}
	var borrows []borrow
	for i, param := range callee.Parameters {
		if param.Variadic {
			return nil, fmt.Sprintf("a call to %s: parameter %s is variadic", name, param.Name.Value), false
		}
		arg := call.Arguments[i]
		if isBorrowType(param.Type) {
			owner := addressOfOperand(arg)
			local, isLocal := lo.locals[owner]
			if recordArg, isRecordSpan := lo.recordSpans[owner]; !isLocal && isRecordSpan {
				// A span of records passed on: the callee's parameter is an
				// alias of the caller's, sharing its leaf memories.
				calleeRecordSpans[param.Name.Value] = recordArg
				calleeAlias[param.Name.Value] = lo.spanRoot(owner)
				continue
			}
			if root, indexExpr, path, isField := elementFieldOperand(arg); isField {
				if recordArg, isRecordSpan := lo.recordSpans[root]; isRecordSpan {
					if _, shadowed := lo.locals[root]; !shadowed {
						// `view(&s[i].f)` / `span(&s[i].f)` over a span of
						// records: the callee's parameter is an alias of the
						// field's leaf memory (`s.f`) at the offset i·N with
						// the field's length (docs/spec/50-borrowing.md §2),
						// as the asm side binds it (summarizeCall).
						field, isArray := recordArg.arrayNamed(path)
						if !isArray {
							return nil, fmt.Sprintf("a call to %s: %s is not an array field of %s's element", name, path, root), false
						}
						count, width := field.length, field.first.width
						elem, _, _ := spanShape(param.Type)
						if int(elem)*8 != width {
							return nil, fmt.Sprintf("a call to %s: the span argument %s has %d-bit elements where %d-bit ones are expected", name, arg.String(), width, elem*8), false
						}
						idx, reason, ok := lo.elementIndex(indexExpr)
						if !ok {
							return nil, reason, false
						}
						if lo.concrete != nil || lo.trapDomainTracked {
							lo.addTrap(cmpTerm("hs", idx, lo.spanLenTerm(root, 32)))
						}
						elemType := typeText(param.Type.(*ast.IndexExpression).Left)
						calleeSpans[param.Name.Value] = spanContract{elemWidth: width, signed: strings.HasPrefix(elemType, "i"), float: elemType == "f32" || elemType == "f64"}
						calleeAlias[param.Name.Value] = lo.spanRoot(root) + path
						calleeOffset[param.Name.Value] = binaryTerm("mul", idx, constTerm(uint64(count), 32))
						calleeLen[param.Name.Value] = constTerm(uint64(count), 32)
						continue
					}
				}
			}
			if contract, isSpanParam := lo.spans[owner]; !isLocal && isSpanParam {
				// A span parameter passed on: the callee's parameter is an
				// alias of the caller's span, sharing its memory
				// (asm/effects.go) — with the caller's own offset and
				// length when the caller's parameter is a derived span.
				elem, _, _ := spanShape(param.Type)
				if int(elem)*8 != contract.elemWidth {
					return nil, fmt.Sprintf("a call to %s: the span argument %s has %d-bit elements where %d-bit ones are expected", name, owner, contract.elemWidth, elem*8), false
				}
				calleeSpans[param.Name.Value] = contract
				calleeAlias[param.Name.Value] = lo.spanRoot(owner)
				if offset, derived := lo.spanOffset[owner]; derived {
					calleeOffset[param.Name.Value] = offset
				}
				if length, derived := lo.spanLen[owner]; derived {
					calleeLen[param.Name.Value] = length
				}
				continue
			}
			if sub, isSub := subsliceOf(arg); isSub && !lo.aggregateChain(&ast.Identifier{Value: sub.span}) {
				// `subslice(w, start, n)` of a span parameter: an alias of
				// the root at the offset start (plus w's own), of length n
				// (asm/derived_spans.go); the C helper's check is a trap
				// obligation. (Over an aggregate or a view: below.)
				contract, isSpanParam := lo.spans[sub.span]
				if _, isLocal := lo.locals[sub.span]; isLocal || !isSpanParam {
					return nil, fmt.Sprintf("a call to %s: subslice of %s, which is not a span parameter", name, sub.span), false
				}
				elem, _, _ := spanShape(param.Type)
				if int(elem)*8 != contract.elemWidth {
					return nil, fmt.Sprintf("a call to %s: the span argument %s has %d-bit elements where %d-bit ones are expected", name, sub.span, contract.elemWidth, elem*8), false
				}
				start, reason, ok := lo.lower(sub.start, 32)
				if !ok {
					return nil, reason, false
				}
				count, reason, ok := lo.lower(sub.count, 32)
				if !ok {
					return nil, reason, false
				}
				length := lo.witnessBound(sub.span) // a table whole: its declared count
				lo.addTrap(cmpTerm("hi", start, length))
				lo.addTrap(cmpTerm("hi", count, binaryTerm("sub", length, start)))
				calleeSpans[param.Name.Value] = contract
				calleeAlias[param.Name.Value] = lo.spanRoot(sub.span)
				calleeOffset[param.Name.Value] = lo.spanIndex(sub.span, start)
				calleeLen[param.Name.Value] = count
				continue
			}
			if view, isView := lo.viewOf(arg); isView {
				// A view passed on: the callee's parameter is the same view
				// over a copy of the owner, written back on return
				// (asm/agg_views.go).
				ownerAgg, reason, ok := lo.viewOwner(view)
				if !ok {
					return nil, reason, false
				}
				hidden := "view#" + view.owner
				bound[hidden] = &oakLocal{agg: ownerAgg.copy()}
				calleeViews[param.Name.Value] = aggView{owner: hidden, offset: view.offset, length: view.length}
				if isWritableSpan(param.Type) {
					borrows = append(borrows, borrow{param: hidden, owner: ownerAgg})
				}
				continue
			}
			if sub, isSub := subsliceOf(arg); isSub {
				if view, ownerAgg, reason, ok := lo.subsliceView(sub); ok {
					hidden := "view#" + view.owner
					bound[hidden] = &oakLocal{agg: ownerAgg.copy()}
					calleeViews[param.Name.Value] = aggView{owner: hidden, offset: view.offset, length: view.length}
					if isWritableSpan(param.Type) {
						borrows = append(borrows, borrow{param: hidden, owner: ownerAgg})
					}
					continue
				} else if reason != "" {
					return nil, fmt.Sprintf("a call to %s: %s", name, reason), false
				}
			}
			if !isLocal || local.agg == nil || local.agg.typ.kind != oakArray {
				return nil, fmt.Sprintf("a call to %s: the span argument %s is not a borrow of an aggregate local", name, arg.String()), false
			}
			bound[param.Name.Value] = &oakLocal{agg: local.agg.copy()}
			if isWritableSpan(param.Type) {
				borrows = append(borrows, borrow{param: param.Name.Value, owner: local.agg})
			}
			continue
		}
		if w, signed, isScalar := contractBits(param.Type); isScalar {
			value, reason, ok := lo.lower(arg, w)
			if !ok {
				return nil, reason, false
			}
			bound[param.Name.Value] = &oakLocal{value: value, width: w, signed: signed}
			if text := typeText(param.Type); text == "f32" || text == "f64" {
				calleeFloats[param.Name.Value] = w
			}
			continue
		}
		typ, ok := lo.oakTypeOf(param.Type)
		if !ok || typ.kind == oakScalar {
			return nil, fmt.Sprintf("a call to %s: parameter %s is not a fixed-width scalar, record, or sum type", name, param.Name.Value), false
		}
		value, reason, ok := lo.valueOf(arg, typ)
		if !ok {
			return nil, reason, false
		}
		// An argument naming a parameter's own aggregate passes it on
		// (the callee reads its array fields as memories, as the machine
		// side's summary binds the caller's record parameter).
		fromParam := false
		if ident, isIdent := arg.(*ast.Identifier); isIdent {
			if local, isLocal := lo.locals[ident.Value]; isLocal {
				fromParam = local.param
			}
		}
		bound[param.Name.Value] = &oakLocal{agg: value, param: fromParam}
	}
	// The caller's package-global cells are the callee's too — the same
	// locals, so the callee's assignments are the caller's final values —
	// unless a parameter of the callee shadows the name.
	for cellName, cell := range lo.cells {
		if _, shadowed := bound[cellName]; !shadowed {
			bound[cellName] = cell
		}
	}
	saved := lo.locals
	savedScope, savedScopeParams := lo.scope, lo.scopeParams
	lo.scopes++
	lo.scope = lo.scopes
	lo.scopeParams = make(map[string]bool, len(callee.Parameters))
	for _, param := range callee.Parameters {
		lo.scopeParams[param.Name.Value] = true
	}
	savedPrimitiveScope := lo.primitiveScope
	lo.primitiveScope = sourcePrimitiveScope(callee)
	savedFloats := lo.floats
	savedSpans, savedAlias := lo.spans, lo.spanAlias
	savedOffset, savedLen := lo.spanOffset, lo.spanLen
	savedViews := lo.views
	savedRecordSpans := lo.recordSpans
	lo.locals = bound
	lo.floats = calleeFloats
	// The callee sees only its own span parameters, each spelled in the
	// caller's names through the alias.
	lo.spans, lo.spanAlias = calleeSpans, calleeAlias
	lo.spanOffset, lo.spanLen = calleeOffset, calleeLen
	lo.views = calleeViews
	lo.recordSpans = calleeRecordSpans
	if lo.inlining == nil {
		lo.inlining = map[string]bool{}
	}
	lo.inlining[name] = true
	return func() {
		lo.primitiveScope = savedPrimitiveScope
		lo.floats = savedFloats
		lo.spans, lo.spanAlias = savedSpans, savedAlias
		lo.spanOffset, lo.spanLen = savedOffset, savedLen
		lo.views = savedViews
		lo.recordSpans = savedRecordSpans
		for _, b := range borrows {
			if final, has := lo.locals[b.param]; has && final.agg != nil {
				leaves(final.agg, b.owner, func(from, to *oakValue) { to.scalar = from.scalar })
			}
		}
		delete(lo.inlining, name)
		if len(lo.inlining) == 0 {
			lo.fenceCall, lo.fenceCallee = 0, ""
		}
		lo.locals = saved
		lo.scope, lo.scopeParams = savedScope, savedScopeParams
	}, "", true
}

// isWritableSpan recognizes `[*]T`, the borrow a callee may write through.
func isWritableSpan(expr ast.Expression) bool {
	index, isIndex := expr.(*ast.IndexExpression)
	if !isIndex || index.Dot {
		return false
	}
	marker, isMarker := index.Index.(*ast.Identifier)
	return isMarker && marker.Value == "*"
}

// isBorrowType recognizes a view or span type, `[]T` or `[*]T`, whatever
// the element.
func isBorrowType(expr ast.Expression) bool {
	index, isIndex := expr.(*ast.IndexExpression)
	if !isIndex || index.Dot {
		return false
	}
	marker, isMarker := index.Index.(*ast.Identifier)
	return isMarker && (marker.Value == "" || marker.Value == "*")
}

// addressOfOperand names the local a `span(&x)` / `view(&x)` argument
// borrows, or a bare span local passed on.
// elementFieldOperand recognizes `view(&s[i].f…)` / `span(&s[i].f…)`: the
// sequence s, the element index, and the field path below the element
// (`.f`, `.f.g`) as a record span's leaf prefix.
func elementFieldOperand(arg ast.Expression) (root string, index ast.Expression, path string, ok bool) {
	call, isCall := arg.(*ast.InvocationExpression)
	if !isCall || len(call.Arguments) != 1 {
		return "", nil, "", false
	}
	fn, isIdent := call.Function.(*ast.Identifier)
	if !isIdent || (fn.Value != "span" && fn.Value != "view") {
		return "", nil, "", false
	}
	prefix, isPrefix := call.Arguments[0].(*ast.PrefixExpression)
	if !isPrefix || prefix.Operator != "&" {
		return "", nil, "", false
	}
	cur, isIndex := prefix.Right.(*ast.IndexExpression)
	if !isIndex || !cur.Dot {
		return "", nil, "", false
	}
	for cur.Dot {
		field, isName := cur.Index.(*ast.Identifier)
		if !isName {
			return "", nil, "", false
		}
		path = "." + field.Value + path
		next, isNext := cur.Left.(*ast.IndexExpression)
		if !isNext {
			return "", nil, "", false
		}
		cur = next
	}
	base, isBase := cur.Left.(*ast.Identifier)
	if !isBase {
		return "", nil, "", false
	}
	return base.Value, cur.Index, path, true
}

func addressOfOperand(arg ast.Expression) string {
	if src := ast.ViewedSpan(arg); src != nil {
		return src.Value
	}
	if call, isCall := arg.(*ast.InvocationExpression); isCall && len(call.Arguments) == 1 {
		if fn, isIdent := call.Function.(*ast.Identifier); isIdent && (fn.Value == "span" || fn.Value == "view") {
			if prefix, isPrefix := call.Arguments[0].(*ast.PrefixExpression); isPrefix && prefix.Operator == "&" {
				if ident, isIdent := prefix.Right.(*ast.Identifier); isIdent {
					return ident.Value
				}
			}
		}
	}
	if ident, isIdent := arg.(*ast.Identifier); isIdent {
		return ident.Value
	}
	return ""
}

// lowerGuard lowers a refinement's construction Name(e): the argument at
// the base width, the predicate over it recorded as a trap obligation (the
// construction traps when the predicate fails; the decider proves every
// recorded trap impossible, or reports the input that reaches it).
func (lo *oakLowering) lowerGuard(name string, guard Guard, arg ast.Expression, width int) (*term, string, bool) {
	if !lo.trapsTracked && !lo.unitConstructions {
		return nil, fmt.Sprintf("a construction of %s", name), false
	}
	baseWidth, signed, ok := contractBits(guard.Base)
	if !ok {
		return nil, fmt.Sprintf("a construction of %s over %s", name, typeText(guard.Base)), false
	}
	value, reason, ok := lo.lower(arg, baseWidth)
	if !ok {
		return nil, reason, false
	}
	holds, reason, ok := lo.guardHolds(guard, value, baseWidth, signed)
	if !ok {
		return nil, fmt.Sprintf("a construction of %s whose predicate contains %s", name, reason), false
	}
	if lo.trapsTracked || lo.concrete != nil || lo.trapDomainTracked {
		// The theorem decider proves the trap impossible. The unit
		// verifier compares the inputs both sides trap on: in its
		// trap-domain lowering the failed predicate is a source trap, and
		// on a witness's input the run stops there, as at any other trap
		// of the body. Its value lowering carries no trap, as for an index
		// or a shift count: no proof stands without the trap domain's.
		lo.addTrap(binaryTerm("xor", truncate(holds, 1), constTerm(1, 1)))
		if lo.witnessTrapped {
			return nil, fmt.Sprintf("a construction of %s whose predicate fails on this input", name), false
		}
	}
	if baseWidth < width {
		return extendTerm(value, baseWidth, width, signed), "", true
	}
	return truncate(value, width), "", true
}

// instructionFunction recognizes a call to a scalar arm64 instruction
// function and names the verifier's term for it with its operand width.
func instructionFunction(call *ast.InvocationExpression) (op string, width int, ok bool) {
	member, isLibrary := call.LibraryMember("arm64")
	if !isLibrary || len(call.Arguments) != 1 {
		return "", 0, false
	}
	switch member {
	case "rev32":
		return "rev", 32, true
	case "rev64":
		return "rev", 64, true
	case "rbit32":
		return "rbit", 32, true
	case "rbit64":
		return "rbit", 64, true
	case "clz32":
		return "clz", 32, true
	case "clz64":
		return "clz", 64, true
	case "cnt32":
		return "cnt", 32, true
	case "cnt64":
		return "cnt", 64, true
	}
	return "", 0, false
}

// binaryInstructionFunction recognizes a call to a two-operand scalar arm64
// instruction function — the variable rotation and the high product — and
// names the verifier's term, the one the ISA lowering gives `ror` with a
// register count and `umulh` (asm/isa_semantics.go).
func binaryInstructionFunction(call *ast.InvocationExpression) (op string, width int, ok bool) {
	member, isLibrary := call.LibraryMember("arm64")
	if !isLibrary || len(call.Arguments) != 2 {
		return "", 0, false
	}
	switch member {
	case "rorv32":
		return "ror", 32, true
	case "rorv64":
		return "ror", 64, true
	case "umulh":
		return "umulh", 64, true
	}
	return "", 0, false
}

// declareTables makes the program's constant tables readable as spans:
// T[k] is the element term the asm side's load through `adrl`/`la` gives,
// len(T) the constant element count.
func (lo *oakLowering) declareTables(tables map[string]Table) {
	for symbol, table := range tables {
		if table.Elem <= 0 {
			continue
		}
		name := TableName(symbol)
		if _, isSpan := lo.spans[name]; isSpan {
			continue // a parameter shadows the table
		}
		lo.spans[name] = spanContract{elemWidth: int(table.Elem) * 8, signed: table.Signed}
		if lo.tableLens == nil {
			lo.tableLens = map[string]int64{}
		}
		if count := table.Size / table.Elem; count > maxVerifiedArrayLength {
			lo.noteLongArray(name, count)
			delete(lo.spans, name)
			continue
		}
		lo.tableLens[name] = table.Size / table.Elem
		if lo.declaredTables == nil {
			lo.declaredTables = map[string]bool{}
		}
		lo.declaredTables[name] = true
	}
}

// largeArrayElements is the element count past which an owned array of
// integer scalars is a span memory on both sides of the verifier rather
// than a set of loop-carried leaves (docs/spec/94-assembler.md §9): a
// loop filling `chunk: [4096]u8` carried thousands of slots into the
// coupling; below the threshold the leaf model proves the small arrays
// it proves today.
const largeArrayElements = 64

// frameSpan is a large owned array in the frame the executor reads and
// writes as the span named by the local: its sp-relative extent and its
// element size (Function.FrameObjects).
type frameSpan struct {
	name         string
	offset, size int64
	elem         int64
	// entry: offset is an entry-relative frame address (the result area's
	// field, resultSpanFields) rather than sp-relative (a frame object).
	entry bool
}

// resultSpanAt reports the result-area span an entry-relative address
// falls in and the byte offset within it.
func (x *pathExecutor) resultSpanAt(addr int64) (frameSpan, int64, bool) {
	for _, fs := range x.frameSpans {
		if fs.entry && addr >= fs.offset && addr < fs.offset+fs.size {
			return fs, addr - fs.offset, true
		}
	}
	return frameSpan{}, 0, false
}

// frameSpanAt reports the large array an sp-relative address falls in
// and the byte offset within it.
func (x *pathExecutor) frameSpanAt(spRel int64) (frameSpan, int64, bool) {
	for _, fs := range x.frameSpans {
		if !fs.entry && spRel >= fs.offset && spRel < fs.offset+fs.size {
			return fs, spRel - fs.offset, true
		}
	}
	return frameSpan{}, 0, false
}

// frameSpanAccess executes a load or store of a large owned array as an
// access of the span named by the local: the element index is the byte
// offset over the element size, plus the register index when the access
// scales it by the element size; a load reads the log over a zero entry
// (the array is zero-filled), a store joins the log at the element's
// width; the fill's wider zero stores (`stp xzr, xzr, [sp, #off]`) split
// into element writes of zero. Any other width, or an index the checker
// did not bound, is refused: the model never widens an access.
func (x *pathExecutor) frameSpanAccess(instr Instruction, state *symbolicState, fs frameSpan, off int64, mem Memory) (string, bool) {
	regs := registerOperands(instr.Operands[:len(instr.Operands)-1])
	if len(regs) == 0 || regs[0].Class == ClassV || isAtomic(instr.Mnemonic) || isExclusiveStore(instr.Mnemonic) || mem.Mode != MemOffset {
		return fmt.Sprintf("an access to the array %s outside the modeled subset (%s)", fs.name, instr.Mnemonic), false
	}
	if off%fs.elem != 0 {
		return fmt.Sprintf("an access to the array %s off its element grid", fs.name), false
	}
	var index *term
	if mem.Index != nil {
		reg, ok := state.read(*mem.Index)
		if !ok {
			return "unbound register read", false
		}
		if int64(1)<<uint(mem.Shift) != fs.elem {
			return fmt.Sprintf("an access to the array %s scaled by %d, not its element size", fs.name, int64(1)<<uint(mem.Shift)), false
		}
		if reg.kind != termConst {
			if _, bounded := state.bounds[mem.Index.Num]; !bounded {
				return fmt.Sprintf("an access to the array %s at an index the checker did not bound", fs.name), false
			}
		}
		index = binaryTerm("add", constTerm(uint64(off/fs.elem), 32), truncate(reg, 32))
	} else {
		index = constTerm(uint64(off/fs.elem), 32)
	}
	width := int(fs.elem) * 8
	if isStoreMnemonic(instr.Mnemonic) {
		// memorySize is the access's whole width: a pair store's two
		// registers each write half of it.
		size := memorySize(instr.Mnemonic, regs[0].Class) / int64(len(regs))
		at := off
		for _, reg := range regs {
			value, ok := state.read(reg)
			if !ok {
				return "unbound register read", false
			}
			switch {
			case size == fs.elem:
				k := index
				if at != off {
					k = binaryTerm("add", index, constTerm(uint64((at-off)/fs.elem), 32))
				}
				state.writes = appendWrite(state.writes, fs.name, k, truncate(value, width), nil)
			case size%fs.elem == 0 && mem.Index == nil && value.kind == termConst && value.value == 0:
				// The fill: zero over a memory that is zero from its marker
				// changes nothing, and logging it would hand every later
				// symbolic read a chain of thousands of constant-index
				// writes (a 4096-byte chunk's fill took the prover's tally
				// past twenty gigabytes). Logged only once the log holds a
				// real write.
				log := state.writes[fs.name]
				if len(log) == 1 && log[0].memory == zeroMemory {
					break
				}
				for e := int64(0); e < size/fs.elem; e++ {
					state.writes = appendWrite(state.writes, fs.name, constTerm(uint64(at/fs.elem+e), 32), constTerm(0, width), nil)
				}
			case size%fs.elem == 0 && mem.Index == nil:
				// A wide store over narrow elements (a record's 8-byte
				// copy over a byte array, BLAKE3's `next = state`): each
				// element takes its bytes of the value, little-endian.
				for e := int64(0); e < size/fs.elem; e++ {
					part := truncate(binaryTerm("shr", value, constTerm(uint64(e*int64(width)), value.width)), width)
					state.writes = appendWrite(state.writes, fs.name, constTerm(uint64(at/fs.elem+e), 32), part, nil)
				}
			default:
				return fmt.Sprintf("a %d-byte store into the %d-byte elements of the array %s", size, fs.elem, fs.name), false
			}
			at += size
		}
		if fs.entry {
			collapseZeroFill(state, fs)
		}
		return "", true
	}
	if !isLoad(instr.Mnemonic) && instr.Mnemonic != "ldp" {
		return fmt.Sprintf("an access to the array %s outside the modeled subset (%s)", fs.name, instr.Mnemonic), false
	}
	size := memorySize(instr.Mnemonic, regs[0].Class) / int64(len(regs))
	if size != fs.elem && (size%fs.elem != 0 || mem.Index != nil) {
		return fmt.Sprintf("a %d-byte load of the %d-byte elements of the array %s", size, fs.elem, fs.name), false
	}
	if size != fs.elem {
		// A wide load over narrow elements (a record's 8-byte copy out
		// of a byte array): the elements' bytes side by side,
		// little-endian.
		for k, reg := range regs {
			var value *term
			for e := int64(0); e < size/fs.elem; e++ {
				at := constTerm(uint64(off/fs.elem+int64(k)*(size/fs.elem)+e), 32)
				part := zeroExtend(x.noteRead(fs.name, len(state.writes[fs.name]), at, x.spanReader.memoryAt(state.writes[fs.name], at, x.element(fs.name, at, width))), int(size)*8)
				if e > 0 {
					part = binaryTerm("shl", part, constTerm(uint64(e*int64(width)), int(size)*8))
				}
				if value == nil {
					value = part
				} else {
					value = binaryTerm("or", value, part)
				}
			}
			state.write(reg, zeroExtend(value, widthOf(reg.Class)))
		}
		return "", true
	}
	for k, reg := range regs {
		// A pair load's second register reads the next element.
		at := index
		if k > 0 {
			at = binaryTerm("add", index, constTerm(uint64(k), 32))
		}
		value := x.noteRead(fs.name, len(state.writes[fs.name]), at, x.spanReader.memoryAt(state.writes[fs.name], at, x.element(fs.name, at, width)))
		if isSignExtendingLoad(instr.Mnemonic) {
			state.write(reg, extendTerm(value, width, widthOf(reg.Class), true))
		} else {
			state.write(reg, zeroExtend(value, widthOf(reg.Class)))
		}
	}
	return "", true
}

// GlobalArrayType is the type text of a top-level array of integer scalars
// as the native backend writes it into Global.Type, from the array's own
// shape: `[64]u8`. The backend writes it rather than handing over the AST
// printer's spelling, which this file must not depend on: when the printer
// moved from `(u8[64])` to `[64]u8` (2026-10-08), globalArrayShape stopped
// recognizing every writable top-level array and their bodies fell back to
// "not modeled", unseen by CI's x86-64 hosts
// (compiler/e2e_native_global_array_test.go).
func GlobalArrayType(bits int, signed bool, count int64) string {
	sign := "u"
	if signed {
		sign = "i"
	}
	return fmt.Sprintf("[%d]%s%d", count, sign, bits)
}

// globalArrayShape reads a writable top-level array's shape from its
// type text (GlobalArrayType's `[64]u8`; older dumps' spellings are read
// too): the element size in bytes, the element count, and the element's
// signedness. Only arrays of integer scalars are spans; a record or an
// array of records stays outside. The shape must account for exactly the
// global's Size, so a misread text cannot admit another layout.
func globalArrayShape(global Global) (elem int64, count int64, signed bool, ok bool) {
	if !global.Aggregate {
		return 0, 0, false, false
	}
	var scalar, length string
	if m := globalArrayType.FindStringSubmatch(global.Type); m != nil {
		length, scalar = m[1], m[2]
	} else {
		// Older dumps spell the same type as (u8[64]) or u8[64].
		typ := global.Type
		if strings.HasPrefix(typ, "(") && strings.HasSuffix(typ, ")") {
			typ = typ[1 : len(typ)-1]
		}
		m := legacyGlobalArrayType.FindStringSubmatch(typ)
		if m == nil {
			return 0, 0, false, false
		}
		scalar, length = m[1], m[2]
	}
	count, err := strconv.ParseInt(length, 10, 64)
	if err != nil || count <= 0 {
		return 0, 0, false, false
	}
	switch scalar {
	case "u8", "i8":
		elem = 1
	case "u16", "i16":
		elem = 2
	case "u32", "i32":
		elem = 4
	case "u64", "i64":
		elem = 8
	default:
		return 0, 0, false, false
	}
	if global.Size%elem != 0 || global.Size/elem != count {
		return 0, 0, false, false
	}
	return elem, count, scalar[0] == 'i', true
}

// maxVerifiedArrayLength is the longest array the verifier reads: it
// counts an array's elements, and compares an index with the count, in 32
// bits. A longer array's count would be read modulo 2^32 — `[4294967297]u8`
// as one element — and a body proven or refused against that reading
// (docs/spec/94-assembler.md, "Arrays the verifier does not count"). Such
// an array is not declared, and a body that names it is not verified.
const maxVerifiedArrayLength = 1<<32 - 1

// noteLongArray records a global or table the verifier does not count.
func (lo *oakLowering) noteLongArray(name string, count int64) {
	if lo.longArrays == nil {
		lo.longArrays = map[string]int64{}
	}
	lo.longArrays[name] = count
}

var globalArrayType = regexp.MustCompile(`^\[([0-9]+)\]([ui](?:8|16|32|64))$`)
var legacyGlobalArrayType = regexp.MustCompile(`^([ui](?:8|16|32|64))\[([0-9]+)\]$`)

// declareGlobalArrays makes the program's writable top-level arrays
// readable and writable as spans named by the global (the machine side
// binds `adrp`/`add :lo12:` of such a global to the span base `&NAME`,
// bindGlobalAddress): NAME[k] is the element, len(NAME) the declared
// count, and the stores through it are compared as a span parameter's
// are (decideSpans). A parameter or a table of the name shadows it.
func (lo *oakLowering) declareGlobalArrays(globals map[string]Global) {
	for name, global := range globals {
		elem, count, signed, isArray := globalArrayShape(global)
		if !isArray {
			continue
		}
		if _, isSpan := lo.spans[name]; isSpan {
			continue
		}
		if count > maxVerifiedArrayLength {
			lo.noteLongArray(name, count)
			continue
		}
		lo.spans[name] = spanContract{elemWidth: int(elem) * 8, signed: signed}
		if lo.tableLens == nil {
			lo.tableLens = map[string]int64{}
		}
		lo.tableLens[name] = count
	}
}

// tableLength recognizes len(T) over a constant table, or over a callee's
// span parameter aliased to one (`sum_view(view(&TABLE))`): the element
// count.
func (lo *oakLowering) tableLength(expr ast.Expression) (int64, bool) {
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall || len(call.Arguments) != 1 {
		return 0, false
	}
	fn, isIdent := call.Function.(*ast.Identifier)
	arg, argIsIdent := call.Arguments[0].(*ast.Identifier)
	if !isIdent || !argIsIdent || fn.Value != "len" {
		return 0, false
	}
	if lo.spanLen[arg.Value] != nil {
		return 0, false // the derived extent, not the whole root table
	}
	length, isTable := lo.tableLens[lo.spanRoot(arg.Value)]
	return length, isTable
}

// isTableLength reports a constant term that is a table's element count:
// the length a caller passes beside the table's address (`adrl xB, T; movz
// wL, #N`), so `view(&T)` handed to a callee is the table passed whole.
func (x *pathExecutor) isTableLength(length *term, owner string) bool {
	if length.kind != termConst || x.fn == nil {
		return false
	}
	for symbol, table := range x.fn.Tables {
		if TableName(symbol) == owner && table.Elem > 0 {
			return int64(length.value&mask(32)) == table.Size/table.Elem
		}
	}
	return false
}

// spanLength recognizes len(v) over a span parameter.
func (lo *oakLowering) spanLength(expr ast.Expression) (string, bool) {
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall || len(call.Arguments) != 1 {
		return "", false
	}
	fn, isIdent := call.Function.(*ast.Identifier)
	arg, argIsIdent := call.Arguments[0].(*ast.Identifier)
	if !isIdent || !argIsIdent || fn.Value != "len" {
		return "", false
	}
	if _, isSpan := lo.spans[arg.Value]; !isSpan {
		if _, isRecord := lo.recordSpans[arg.Value]; !isRecord {
			return "", false
		}
	}
	return spanLenName(lo.spanRoot(arg.Value)), true
}

// lower turns a pure expression over the parameters into a term of the
// result width; reports the construct it cannot express.
func (lo *oakLowering) lower(expr ast.Expression, width int) (*term, string, bool) {
	switch e := expr.(type) {
	case *ast.Identifier:
		// A read in a wider context widens by its type's signedness:
		// widening is value-preserving (docs/spec/20-types.md section
		// 11.1), so an i32 -1 summed into an i64 is -1, not 4294967295.
		// adaptWidth alone zero-extends, right for the unsigned types only.
		if local, isLocal := lo.locals[e.Value]; isLocal {
			if local.agg != nil {
				return nil, fmt.Sprintf("the aggregate %s in scalar position", e.Value), false
			}
			if local.signed && local.width > 1 && local.width < width {
				return extendTerm(adaptWidth(local.value, local.width), local.width, width, true), "", true
			}
			return adaptWidth(local.value, width), "", true
		}
		if w, isParam := lo.params[e.Value]; isParam {
			signed := lo.signed[e.Value] && w > 1 && w < width
			if value, isConcrete := lo.concrete[e.Value]; isConcrete {
				if signed {
					return constTerm(signExtendBits(value&mask(w), w)&mask(width), width), "", true
				}
				return constTerm(value&mask(w), width), "", true
			}
			if signed {
				return extendTerm(paramTerm(e.Value, w), w, width, true), "", true
			}
			return truncate(paramTerm(e.Value, w), width), "", true
		}
		if value, _, ok := lo.constantValue(e.Value, width); ok {
			return constTerm(value, width), "", true
		}
		if global, isGlobal := lo.globals[e.Value]; isGlobal {
			cell := cellEntry(e.Value, global)
			if w := cellWidth(global); w > 1 && w < width {
				if _, signed, ok := contractBits(&ast.Identifier{Value: global.Type}); ok && signed {
					return extendTerm(cell, w, width, true), "", true
				}
			}
			return adaptWidth(cell, width), "", true
		}
		return nil, fmt.Sprintf("identifier %s (not a parameter)", e.Value), false
	case *ast.IntegerLiteral:
		return constTerm(uint64(e.Value), width), "", true
	case *ast.FloatLiteral:
		if width != 32 && width != 64 {
			return nil, "a float literal outside a float context", false
		}
		// Round the source text directly to the context's width. Narrowing
		// the parser's f64 cache can double-round an f32 literal.
		value, ok := typechecker.FloatLiteralValue(e.Text, fmt.Sprintf("f%d", width))
		if !ok {
			return nil, fmt.Sprintf("floating-point literal %q does not fit f%d", e.Text, width), false
		}
		t, _ := floatLiteralBits(value, width)
		return t, "", true
	case *ast.PrefixExpression:
		switch e.Operator {
		case "!":
			// A negated condition in value position: 1 or 0 at the width.
			cond, reason, ok := lo.lowerCondition(e)
			if !ok {
				return nil, reason, false
			}
			return zeroExtend(truncate(cond, 1), width), "", true
		case "^", "-":
			// Like a binary operator, a complement or negation narrower than
			// its context works at its operand's width and is then widened:
			// `^x` over a u8 is at most 255 in a u64 context.
			if _, isFloat := lo.floatWidthOf(e.Right); !isFloat {
				w, signed, scalar := lo.valueContract(e.Right)
				if !scalar && !contextualScalar(e.Right) {
					// Not a literal the context types: an operand whose
					// type is not known has no width to negate at. The
					// context's width negated `-u16_trapping_add(c, c)` at
					// 32 bits in a u32 result.
					return nil, "a negation or complement of an operand of unknown type", false
				}
				if scalar && w > 1 && w < width {
					if lo.contextTyped(e.Right) {
						return nil, contextTypedReason, false
					}
					narrow, reason, ok := lo.lower(e, w)
					if !ok {
						return nil, reason, false
					}
					return extendTerm(narrow, w, width, signed), "", true
				}
			}
		}
		switch e.Operator {
		case "^":
			operand, reason, ok := lo.lower(e.Right, width)
			if !ok {
				return nil, reason, false
			}
			return binaryTerm("xor", operand, constTerm(mask(width), width)), "", true
		case "-":
			operand, reason, ok := lo.lower(e.Right, width)
			if !ok {
				return nil, reason, false
			}
			if _, isFloat := lo.floatWidthOf(e.Right); isFloat {
				// Negation of a float flips the sign bit (total, NaN included).
				return binaryTerm("xor", operand, constTerm(uint64(1)<<uint(width-1), width)), "", true
			}
			// Unary minus wraps at the width (two's complement), as the
			// backend's `neg` does.
			return binaryTerm("sub", constTerm(0, width), operand), "", true
		}
		return nil, fmt.Sprintf("prefix operator %s", e.Operator), false
	case *ast.Boolean:
		// Bool lowers to its C representation: 1 or 0 at the result width.
		if e.Value {
			return constTerm(1, width), "", true
		}
		return constTerm(0, width), "", true
	case *ast.IndexExpression:
		// An element or field read widens by its type's signedness, as an
		// identifier's read does.
		if own, signed, ok := lo.operandContract(e); ok && signed && own > 1 && own < width {
			t, reason, ok := lo.lower(e, own)
			if !ok {
				return nil, reason, false
			}
			return extendTerm(t, own, width, true), "", true
		}
		if t, _, handled, reason, ok := lo.recordSpanField(e); handled {
			if !ok {
				return nil, reason, false
			}
			return adaptWidth(t, width), "", true
		}
		if lo.aggregateChain(e) {
			// A scalar leaf of an aggregate: a field, an element, or a field
			// of a call's or a literal's value.
			leaf, reason, ok := lo.readPlace(e)
			if !ok {
				return nil, reason, false
			}
			if leaf.typ.kind != oakScalar {
				return nil, fmt.Sprintf("the aggregate %s in scalar position", e.String()), false
			}
			return adaptWidth(leaf.scalar, width), "", true
		}
		element, _, reason, ok := lo.spanElementTerm(e)
		if !ok {
			return nil, reason, false
		}
		return adaptWidth(element, width), "", true
	case *ast.InvocationExpression:
		// The scalar instruction functions (docs/spec/92-ffi.md section 3.2)
		// are the verifier's own unary instruction terms — the ISA lowering
		// and the Oak lowering share their semantics (Oak.Intrinsics).
		if member, isSimd := simdMember(e); isSimd {
			// The scalar-valued vector operations (asm/verify_simd.go).
			return lo.simdScalar(member, e, width)
		}
		if member, memberWidth, isInstruction := instructionFunction(e); isInstruction {
			operand, reason, ok := lo.lower(e.Arguments[0], memberWidth)
			if !ok {
				return nil, reason, false
			}
			value := binaryTerm(member, truncate(operand, memberWidth), constTerm(0, memberWidth))
			if memberWidth < width {
				return zeroExtend(value, width), "", true
			}
			return truncate(value, width), "", true
		}
		if member, memberWidth, isInstruction := binaryInstructionFunction(e); isInstruction {
			left, reason, ok := lo.lower(e.Arguments[0], memberWidth)
			if !ok {
				return nil, reason, false
			}
			right, reason, ok := lo.lower(e.Arguments[1], memberWidth)
			if !ok {
				return nil, reason, false
			}
			value := binaryTerm(member, truncate(left, memberWidth), truncate(right, memberWidth))
			if memberWidth < width {
				return zeroExtend(value, width), "", true
			}
			return truncate(value, width), "", true
		}
		if ident, isIdent := e.Function.(*ast.Identifier); isIdent && ident.Value == "len" && len(e.Arguments) == 1 {
			if view, isView := lo.viewOf(e.Arguments[0]); isView {
				return adaptWidth(view.length, width), "", true // a view's length (asm/agg_views.go)
			}
		}
		if ident, isIdent := e.Function.(*ast.Identifier); isIdent && ident.Value == "len" && len(e.Arguments) == 1 && lo.aggregateChain(e.Arguments[0]) {
			// len of an owned array: its declared length.
			place, reason, ok := lo.placeOf(e.Arguments[0])
			if !ok {
				return nil, reason, false
			}
			if place.typ.kind != oakArray {
				return nil, "len of a non-array aggregate", false
			}
			return constTerm(uint64(place.typ.length), width), "", true
		}
		if length, isTable := lo.tableLength(e); isTable {
			return constTerm(uint64(length), width), "", true
		}
		if name, isLen := lo.spanLength(e); isLen {
			if arg := e.Arguments[0].(*ast.Identifier).Value; lo.spanLen[arg] != nil {
				return lo.spanLenTerm(arg, width), "", true // a derived span's count
			}
			if value, isConcrete := lo.concrete[name]; isConcrete {
				return constTerm(value, width), "", true
			}
			return zeroExtend(truncate(paramTerm(name, 32), width), width), "", true
		}
		// An atomic is a read of the cell its storage path names and a
		// write into its span's log (docs/spec/65-machine-memory.md
		// section 7a, asm/atomics.go): the order is the checker's concern,
		// the values the terms'.
		if ident, isIdent := e.Function.(*ast.Identifier); isIdent {
			if spec, isAtomic := semir.LookupAtomicBuiltin(ident.Value); isAtomic {
				if !spec.ReturnsValue() {
					return nil, "the atomic " + ident.Value + " in value position", false
				}
				return lo.lowerAtomic(spec, e, width)
			}
		}
		// A call to a program function in the subset is inlined
		// (docs/spec/125-verification.md §3).
		if ident, isIdent := e.Function.(*ast.Identifier); isIdent {
			if callee, known := lo.functions[ident.Value]; known {
				return lo.inlineCall(callee, e, width)
			}
			if extern, isExtern := lo.externs[ident.Value]; isExtern {
				return lo.lowerExternCall(extern, e, width)
			}
			if guard, isGuard := lo.guardOf(e); isGuard && len(e.Arguments) == 1 {
				return lo.lowerGuard(ident.Value, guard, e.Arguments[0], width)
			}
			if typechecker.FloatIntrinsicName(ident.Value) {
				return lo.lowerFloatIntrinsic(ident.Value, e, width)
			}
		}
		// The saturating and trapping forms of the checked arithmetic family
		// (docs/spec/20-types.md section 11.1a), after a program function of
		// the same spelling.
		if ident, isIdent := e.Function.(*ast.Identifier); isIdent && len(e.Arguments) == 2 {
			if prim, op, kind, isArithmetic := typechecker.ArithmeticParts(ident.Value); isArithmetic && op != "checked" {
				return lo.lowerArithmetic(ident.Value, prim, op, kind, e, width)
			}
		}
		// Primitive constructors (u32(x), widening) and the explicit
		// conversions {target}_trunc_{source} / {target}_bits_{source}.
		ident, isIdent := e.Function.(*ast.Identifier)
		if !isIdent || len(e.Arguments) != 1 {
			return nil, "a call", false
		}
		if lo.refinementCall(e) {
			// One the guards above did not take: it is not a primitive's
			// constructor, whatever it is called.
			return nil, fmt.Sprintf("a construction of %s", ident.Value), false
		}
		target := ""
		switch ident.Value {
		case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64":
			target = ident.Value
			// The integer constructor over a float is the conversion toward
			// zero (asm/floats_lowering.go); the `_bits_` forms below stay
			// bit moves.
			if len(e.Arguments) == 1 {
				if _, srcFloat := lo.floatWidthOf(e.Arguments[0]); srcFloat {
					return lo.floatConversion(target, e.Arguments[0], width)
				}
			}
		case "f32", "f64":
			if len(e.Arguments) == 1 {
				return lo.floatConversion(ident.Value, e.Arguments[0], width)
			}
		default:
			if t, op, src, isConv := typechecker.ConversionParts(ident.Value); isConv {
				if typechecker.IsStorageFloatName(t) || typechecker.IsStorageFloatName(src) {
					// f16, bf16, f8e4m3, f8e5m2: the formats' patterns and
					// their widening and narrowing are not modeled here. A
					// `bits` row read as an integer move made f32(x) over
					// the pattern an integer conversion.
					return nil, fmt.Sprintf("the conversion %s of a storage float format (not modeled at the bit level)", ident.Value), false
				}
				floatSource := src == "f32" || src == "f64"
				floatTarget := t == "f32" || t == "f64"
				switch {
				case floatSource && op == "bits":
					target = t // a bit move, below
				case (floatSource || floatTarget) && (op == "trunc" || op == "round" || op == "saturating") && len(e.Arguments) == 1:
					// A float converted toward zero (trunc: the backend traps
					// out of range, an obligation here, and the value on the
					// other paths is the conversion's; saturating: it
					// saturates, as fcvtz* does), or a float rounded to
					// another width (round).
					if op == "trunc" && floatSource && !floatTarget {
						return lo.floatConversionTrapping(t, src, e.Arguments[0], width, true)
					}
					return lo.floatConversionTrapping(t, src, e.Arguments[0], width, false)
				case op == "saturating" && !floatSource && !floatTarget && len(e.Arguments) == 1:
					return lo.saturatingConversion(t, src, e.Arguments[0], width)
				case op == "trunc" || op == "bits":
					target = t
				}
			}
		}
		if target != "" {
			targetBits, targetSigned, _ := contractBits(&ast.Identifier{Value: target})
			// The operand at its own width; widening extends by the
			// operand's signedness, narrowing keeps the low bits; then the
			// converted value sits in the context at the target's signedness.
			var converted *term
			srcWidth, srcSigned, known := lo.operandContract(e.Arguments[0])
			if _, _, source, named := typechecker.ConversionParts(ident.Value); named {
				// A named conversion states its operand's type, and the
				// checker types the operand by it.
				srcWidth, srcSigned, known = contractBits(&ast.Identifier{Value: source})
			} else if lo.contextTyped(e.Arguments[0]) {
				return nil, contextTypedReason, false
			}
			if known {
				operand, reason, ok := lo.lower(e.Arguments[0], srcWidth)
				if !ok {
					return nil, reason, false
				}
				if srcWidth < targetBits {
					converted = extendTerm(operand, srcWidth, targetBits, srcSigned)
				} else {
					converted = truncate(operand, targetBits)
				}
			} else {
				operand, reason, ok := lo.lower(e.Arguments[0], targetBits)
				if !ok {
					return nil, reason, false
				}
				converted = operand
			}
			if targetBits < width {
				return extendTerm(converted, targetBits, width, targetSigned), "", true
			}
			return truncate(converted, width), "", true
		}
		return nil, fmt.Sprintf("call to %s", ident.Value), false
	case *ast.InfixExpression:
		// A comparison or a condition in value position is a Bool result:
		// 1 or 0 at the result width (`is_zero: (v: u64) -> Bool = v == 0`).
		if _, isComparison := oakComparisons[e.Operator]; isComparison || e.Operator == "&&" || e.Operator == "||" {
			cond, reason, ok := lo.lowerCondition(e)
			if !ok {
				return nil, reason, false
			}
			return zeroExtend(truncate(cond, width), width), "", true
		}
		if _, isFloat := lo.floatWidthOf(e.Left); isFloat || func() bool { _, isFloat = lo.floatWidthOf(e.Right); return isFloat }() {
			// Floating-point arithmetic: the IEEE operation at the wider
			// operand's width as an uninterpreted term (asm/floats_ops.go),
			// the narrower operand widened first (lowerFloatOperands); the
			// backends never contract, so `a * b + c` is two operations.
			op, known := map[string]string{"+": "fadd", "-": "fsub", "*": "fmul", "/": "fdiv"}[e.Operator]
			if !known {
				return nil, fmt.Sprintf("floating-point %s", e.Operator), false
			}
			left, right, w, reason, ok := lo.lowerFloatOperands(e.Left, e.Right, width)
			if !ok {
				return nil, reason, false
			}
			return adaptWidth(lo.floatOp(op, w, left, right), width), "", true
		}
		if e.Operator == "/" || e.Operator == "%" {
			// Unsigned division and remainder by a constant power of two
			// are a shift and a mask. The theorem decider also handles
			// signed power-of-two magnitudes and all unsigned byte divisors
			// exactly. Otherwise the quotient is
			// the uninterpreted operation udiv/sdiv of the operands at
			// their width (asm/floats_ops.go) and the remainder is
			// a - (a / b) * b, the machines' definition (Oak.IntegerDivision;
			// the AArch64 lowering's msub, RISC-V's rem); a zero divisor
			// traps, which the theorem decider states as an obligation and
			// the asm verifier meets in the lowering's guard.
			w, signed, isScalar := lo.operandContract(e)
			if !isScalar {
				return nil, fmt.Sprintf("operator %s over operands without a contract", e.Operator), false
			}
			if w == 0 {
				w = width
			}
			if w < width && lo.contextTyped(e) {
				return nil, contextTypedReason, false
			}
			left, reason, okL := lo.lower(e.Left, w)
			if !okL {
				return nil, reason, false
			}
			right, reason, okR := lo.lower(e.Right, w)
			if !okR {
				return nil, reason, false
			}
			if !signed && right.kind == termConst && right.value != 0 && right.value&(right.value-1) == 0 {
				if e.Operator == "%" {
					return adaptWidth(binaryTerm("and", left, constTerm(right.value-1, w)), width), "", true
				}
				return adaptWidth(binaryTerm("shr", left, constTerm(uint64(bits.TrailingZeros64(right.value)), w)), width), "", true
			}
			if signed && lo.exactSignedPowerOfTwo && right.kind == termConst {
				if value := signedPowerOfTwoDivision(left, right.value, e.Operator == "%"); value != nil {
					return extendTerm(value, w, width, true), "", true
				}
			}
			if lo.trapsTracked || lo.trapDomainTracked {
				lo.addTrap(cmpTerm("eq", right, constTerm(0, w)))
			}
			if lo.concrete != nil {
				// A witness run: a zero divisor is Oak trapping on this
				// input (on this path), and the run stops there.
				lo.addTrap(cmpTerm("eq", right, constTerm(0, w)))
				if lo.witnessTrapped {
					return nil, "a zero divisor on this input", false
				}
			}
			if !signed && w == 8 && lo.exactUnsignedByteDivision && (right.kind != termConst || right.value != 0) {
				return adaptWidth(unsignedByteDivision(left, right, e.Operator == "%"), width), "", true
			}
			op := "udiv"
			if signed {
				op = "sdiv"
			}
			if lo.arch == ArchRV64 {
				op = "rv." + op
			}
			quotient := floatTerm(op, w, left, right)
			if e.Operator == "%" {
				return extendTerm(binaryTerm("sub", left, binaryTerm("mul", quotient, right)), w, width, signed), "", true
			}
			return extendTerm(quotient, w, width, signed), "", true
		}
		op, ok := oakOps[e.Operator]
		if !ok {
			return nil, fmt.Sprintf("operator %s", e.Operator), false
		}
		// An operation narrower than its context (`x + 1` over u32 returned
		// as u64) wraps at its own width and is then widened by its type's
		// signedness (docs/spec/20-types.md section 11.1). At the context
		// width it never wrapped: a theorem false at x = 4294967295 was
		// decided, and a certificate agreed.
		w, signed, scalar := lo.operandContract(e)
		if !scalar && !(contextualScalar(e.Left) && contextualScalar(e.Right)) {
			// Only an expression of literals takes the context's width.
			return nil, "an arithmetic operand with unknown result width", false
		}
		if scalar && w > 1 && w < width {
			if lo.contextTyped(e) {
				return nil, contextTypedReason, false
			}
			narrow, reason, ok := lo.lower(e, w)
			if !ok {
				return nil, reason, false
			}
			return extendTerm(narrow, w, width, signed), "", true
		}
		left, reason, okL := lo.lower(e.Left, width)
		if !okL {
			return nil, reason, false
		}
		right, reason, okR := lo.lower(e.Right, width)
		if !okR {
			return nil, reason, false
		}
		if (op == "shl" || op == "shr") && right.kind != termConst {
			// Oak traps at the width; the machine wraps the count. Under
			// the theorem decider the trap is a recorded obligation and
			// the shift below the width is the machine's.
			if lo.trapsTracked {
				lo.addTrap(cmpTerm("hs", right, constTerm(uint64(width), width)))
				return binaryTerm(op, left, right), "", true
			}
			if lo.maxValue(right) < uint64(width) {
				// A count whose range stays below the width never traps,
				// so Oak's shift is the machine's (asm/range.go).
				return binaryTerm(op, left, right), "", true
			}
			return lo.lowerVariableShift(e, op, left, right, width)
		}
		if (op == "shl" || op == "shr") && right.kind == termConst && right.value >= uint64(width) && (lo.trapsTracked || lo.concrete != nil || lo.trapDomainTracked) {
			// A folded out-of-range count still contributes a theorem trap.
			// On a witness input it traps if the path is live; a dead arm's count (the
			// other arm's arithmetic, `(k - 8) * 8` under `k < 8`) traps
			// nothing, and its value is discarded by the merge. A
			// symbolic run keeps the machine's wrapped shift: the
			// machine's guard traps there too, which the witness inputs
			// check (machineTrapsWhereOakYields).
			lo.addTrap(constTerm(1, 1))
			if lo.witnessTrapped {
				return nil, "a shift count reaching the width on this input", false
			}
		}
		return binaryTerm(op, left, right), "", true
	case *ast.BlockExpression:
		return lo.lowerBlock(e.Block, width)
	case *ast.QuantifierExpression:
		t, reason, ok := lo.lowerQuantifier(e)
		if !ok {
			return nil, reason, false
		}
		return zeroExtend(t, width), "", true
	case *ast.MatchExpression:
		// A value-position Bool conditional over a comparison of parameters:
		// `a < b ? b | a`. The comparison happens at the operands' own width
		// and signedness; the arms are lowered at the result width.
		whenTrue, whenFalse, isBool := boolConditional(e)
		if !isBool {
			value, reason, ok := lo.selectMatch(e, func(body ast.Expression) (*oakValue, string, bool) {
				t, reason, ok := lo.lower(body, width)
				if !ok {
					return nil, reason, false
				}
				return &oakValue{typ: &oakType{kind: oakScalar, width: width}, scalar: t}, "", true
			})
			if !ok {
				return nil, reason, false
			}
			return value.scalar, "", true
		}
		cond, reason, ok := lo.lowerCondition(e.Scrutinee)
		if !ok {
			return nil, reason, false
		}
		if lo.concrete != nil && cond.kind == termConst {
			// Decided on a witness input: the arm taken alone.
			if cond.value&1 == 1 {
				return lo.lower(whenTrue, width)
			}
			return lo.lower(whenFalse, width)
		}
		// Each arm on the locals before it, the locals after selected on
		// the condition (forkLocals): an arm's block may assign a local or
		// a package cell before its value.
		var left, right *term
		reason, ok = lo.forkLocals(cond,
			func() (reason string, ok bool) { left, reason, ok = lo.lower(whenTrue, width); return },
			func() (reason string, ok bool) { right, reason, ok = lo.lower(whenFalse, width); return })
		if !ok {
			return nil, reason, false
		}
		return iteTerm(cond, left, right), "", true
	}
	return nil, fmt.Sprintf("%T", expr), false
}

// lowerQuantifier lowers `forall (x: T) { body }` / `exists (x: T) { body }`
// (docs/spec/10-syntax.md section 3e): each binder is a fresh parameter
// of its scalar width (`x@qN`; Bool 1, u8/i8 8, u16/i16 16), the body is
// lowered to its bit with the binders as locals, and the result is the
// quantifier term over the innermost binder outward. A binder over a sum
// type is left to the enumeration rung (the tag would need its domain
// hypothesis inside the elimination). The symbolic fold takes pure bodies
// whose traps the theorem decider proves impossible at every assignment
// (lo.reach); sequential writes, and traps elsewhere than in a theorem,
// require the ordered, short-circuit enumeration used by the interpreter.
func (lo *oakLowering) lowerQuantifier(expr *ast.QuantifierExpression) (*term, string, bool) {
	defer lo.enterPrimitiveScope()()

	if expr.Body == nil || expr.Body.Block == nil {
		return nil, "a quantifier without a body", false
	}
	if lo.locals == nil {
		lo.locals = map[string]*oakLocal{}
	}
	type bound struct {
		name  string
		fresh string
		width int
		param *term
		prev  *oakLocal
		had   bool
	}
	binders := make([]bound, 0, len(expr.Binders))
	restore := func() {
		for i := len(binders) - 1; i >= 0; i-- {
			b := binders[i]
			if b.had {
				lo.locals[b.name] = b.prev
			} else {
				delete(lo.locals, b.name)
			}
		}
	}
	for _, binder := range expr.Binders {
		// Quantified inferred bindings are outside this bounded fragment.
		// Hide an outer same-named source binding rather than borrowing its type.
		lo.primitiveScope[binder.Name.Value] = nil
		width, signed, isScalar := contractBits(binder.Type)
		if typeText(binder.Type) == "Bool" {
			width, signed, isScalar = 1, false, true
		}
		if !isScalar || width > 16 {
			restore()
			return nil, fmt.Sprintf("a quantifier over %s (the bit level takes Bool and the 8- and 16-bit integers)", typeText(binder.Type)), false
		}
		lo.quantifiers++
		fresh := fmt.Sprintf("%s@q%d", binder.Name.Value, lo.quantifiers)
		lo.params[fresh] = width
		lo.signed[fresh] = signed
		prev, had := lo.locals[binder.Name.Value]
		param := paramTerm(fresh, width)
		lo.locals[binder.Name.Value] = &oakLocal{value: param, width: width, signed: signed}
		binders = append(binders, bound{name: binder.Name.Value, fresh: fresh, width: width, param: param, prev: prev, had: had})
	}
	outer := lo.quantifierTraps
	var traps []*term
	lo.quantifierTraps = &traps
	body, reason, ok := lo.lowerBlock(expr.Body.Block, 1)
	lo.quantifierTraps = outer
	restore()
	if len(traps) > 0 && (!lo.trapsTracked || lo.concrete != nil || lo.trapDomainTracked) {
		// Only the theorem decider proves a body's traps impossible
		// (dischargeObligations).
		return nil, "a quantifier body may trap before or after its deciding assignment", false
	}
	if !ok {
		return nil, reason, false
	}
	boundNames := make(map[string]bool, len(binders))
	for _, b := range binders {
		boundNames[b.fresh] = true
	}
	if termHasUninterpretedUsing(body, boundNames) {
		return nil, "an uninterpreted operation over a quantifier's bound variable", false
	}
	for _, trap := range traps {
		if termHasUninterpretedUsing(trap, boundNames) {
			return nil, "an uninterpreted operation over a quantifier's bound variable", false
		}
	}
	op := "exists"
	if expr.Universal {
		op = "forall"
	}
	t := truncate(body, 1)
	for i := len(binders) - 1; i >= 0; i-- {
		t = quantTerm(op, binders[i].fresh, binders[i].width, t, binders[i].param)
	}
	if len(traps) > 0 {
		// The term is the body over every assignment, and the
		// enumeration stops at the deciding one (docs/spec/10-syntax.md
		// section 3e): a trap past it never runs, one before it is the
		// quantifier's trap. The term stands for the quantifier only
		// where no assignment traps, so the traps, each under the body's
		// own guards, are closed over the binders for the decider to
		// prove impossible. An enclosing body closes them over its
		// binders in turn.
		reach := disjoinTraps(traps)
		for i := len(binders) - 1; i >= 0; i-- {
			reach = quantTerm("exists", binders[i].fresh, binders[i].width, reach, binders[i].param)
		}
		if outer != nil {
			*outer = append(*outer, reach)
		} else {
			lo.reach = append(lo.reach, reach)
		}
	}
	return t, "", true
}

// lowerCondition lowers a Bool condition — a comparison, or comparisons
// joined by && and || — to a 0/1 term. Oak's && and || short-circuit, but
// over pure comparisons of parameters evaluation order is unobservable, so
// the strict and/or is the same function.
func (lo *oakLowering) lowerCondition(expr ast.Expression) (*term, string, bool) {
	// A block in condition position — a parenthesized condition `(a &&
	// b) ? { … }` (the prover's address_owner), or an inlined predicate's
	// body with its bindings before the test (`!has_mark(…)` in
	// type_refs): its statements run, and its last expression is the
	// condition, as aggregateValue reads a block.
	if block, isBlock := expr.(*ast.BlockExpression); isBlock && block.Block != nil && len(block.Block.Statements) > 0 {
		defer lo.enterPrimitiveScope()()
		stmts := block.Block.Statements
		last, isExpr := stmts[len(stmts)-1].(*ast.ExpressionStatement)
		if !isExpr || last.Expression == nil {
			return nil, "a block condition that does not end in an expression", false
		}
		for _, stmt := range stmts[:len(stmts)-1] {
			if reason, ok := lo.runStatement(stmt); !ok {
				return nil, reason, false
			}
		}
		return lo.lowerCondition(last.Expression)
	}
	infix, isInfix := expr.(*ast.InfixExpression)
	if !isInfix {
		// A literal condition (`true ? { … }`, a scope idiom): its bit.
		if lit, isLit := expr.(*ast.Boolean); isLit {
			if lit.Value {
				return constTerm(1, 1), "", true
			}
			return constTerm(0, 1), "", true
		}
		// A Bool value in condition position: a parameter, local, or field
		// (its 1/0 representation), or its negation.
		if prefix, isNot := expr.(*ast.PrefixExpression); isNot && prefix.Operator == "!" {
			inner, reason, ok := lo.lowerCondition(prefix.Right)
			if !ok {
				return nil, reason, false
			}
			return binaryTerm("xor", truncate(inner, 1), constTerm(1, 1)), "", true
		}
		if width, _, isScalar := lo.operandContract(expr); isScalar && width == 1 {
			value, reason, ok := lo.lower(expr, 1)
			if !ok {
				return nil, reason, false
			}
			return value, "", true
		}
		return nil, fmt.Sprintf("a condition that is not a comparison (%T)", expr), false
	}
	if infix.Operator == "&&" || infix.Operator == "||" {
		left, reason, okL := lo.lowerCondition(infix.Left)
		if !okL {
			return nil, reason, false
		}
		// The right operand runs only when the left one did not decide.
		guard := left
		if infix.Operator == "||" {
			guard = notTerm(left)
		}
		if guard.kind == termConst && guard.value&1 == 0 {
			return left, "", true
		}
		// Capture the skipped values of locals when either path is possible.
		// Stores with no symbolic state join must remain open on that path.
		conditional := guard.kind != termConst
		var skipped map[string]localSnapshot
		if conditional && len(lo.locals) != 0 && ast.ExpressionMayWrite(infix.Right, func(*ast.InvocationExpression) bool { return false }, nil) {
			skipped = lo.snapshotLocals()
		}
		prior, priorScope := lo.conditionalOperand, lo.guardScope
		lo.conditionalOperand = prior || conditional
		if conditional {
			lo.guardScope = lo.scope
		}
		restore := lo.underPath(guard)
		right, reason, okR := lo.lowerCondition(infix.Right)
		restore()
		lo.conditionalOperand, lo.guardScope = prior, priorScope
		if !okR {
			return nil, reason, false
		}
		if skipped != nil {
			lo.mergeLocals(notTerm(guard), skipped)
		}
		op := "and"
		if infix.Operator == "||" {
			op = "or"
		}
		return binaryTerm(op, truncate(left, 1), truncate(right, 1)), "", true
	}
	codes, isComparison := oakComparisons[infix.Operator]
	if !isComparison {
		return nil, fmt.Sprintf("condition operator %s", infix.Operator), false
	}
	if infix.Operator == "==" || infix.Operator == "!=" {
		// Records, arrays, and sum types compare structurally
		// (docs/spec/40-records.md section 16, 30-adts-patterns.md section
		// 14): the contract the lowering written in Oak builds (lower.oak
		// agg_eq, Oak.AggregateEquality).
		if typ, isAggregate := lo.aggregateOperandType(infix.Left, infix.Right); isAggregate {
			left, reason, okL := lo.valueOf(infix.Left, typ)
			if !okL {
				return nil, reason, false
			}
			right, reason, okR := lo.valueOf(infix.Right, typ)
			if !okR {
				return nil, reason, false
			}
			equal, reason, ok := aggregateEqual(left, right)
			if !ok {
				return nil, reason, false
			}
			if infix.Operator == "!=" {
				return notTerm(equal), "", true
			}
			return equal, "", true
		}
	}
	if _, isFloat := lo.floatWidthOf(infix.Left); isFloat || func() bool { _, isFloat = lo.floatWidthOf(infix.Right); return isFloat }() {
		// IEEE comparison over the bit patterns (asm/floats_lowering.go),
		// at the wider operand's width (lowerFloatOperands).
		left, right, w, reason, ok := lo.lowerFloatOperands(infix.Left, infix.Right, 64)
		if !ok {
			return nil, reason, false
		}
		compared, ok := floatCompare(infix.Operator, left, right, w)
		if !ok {
			return nil, fmt.Sprintf("float comparison %s", infix.Operator), false
		}
		return compared, "", true
	}
	width, signed, ok := lo.operandContract(infix)
	if !ok {
		return nil, "a comparison with no parameter operand (its width is unknown)", false
	}
	left, reason, okL := lo.lower(infix.Left, width)
	if !okL {
		return nil, reason, false
	}
	right, reason, okR := lo.lower(infix.Right, width)
	if !okR {
		return nil, reason, false
	}
	code := codes[0]
	if signed {
		code = codes[1]
	}
	return cmpTerm(code, left, right), "", true
}

// cellValueType is the value type a span element holds: T for an atomic
// cell `Atomic[T]` (docs/spec/65-machine-memory.md section 7a), the type
// itself otherwise. The element's signedness is T's: an `Atomic[i16]`
// holding -16 loads as -16, and read as unsigned by its spelling it
// compared as 65520, the zero-extended reading the native load had too.
func cellValueType(elemType string) string {
	if strings.HasPrefix(elemType, "Atomic[") && strings.HasSuffix(elemType, "]") {
		return elemType[len("Atomic[") : len(elemType)-1]
	}
	return elemType
}

// signExtendBits sign-extends the low w bits of v to 64 bits.
func signExtendBits(v uint64, w int) uint64 {
	if w <= 0 || w >= 64 {
		return v
	}
	shift := uint(64 - w)
	return uint64(int64(v<<shift) >> shift)
}

// constantValue reads a constant global's value at width: the bit pattern
// at its declared width, sign-extended when the type is signed and width is
// wider, masked when narrower — the value the native backend materialized
// (nativegen's constant). Reports the declared width beside the value.
func (lo *oakLowering) constantValue(name string, width int) (uint64, int, bool) {
	c, isConst := lo.constants[name]
	if !isConst {
		return 0, 0, false
	}
	cw, signed, ok := contractBits(&ast.Identifier{Value: c.Type})
	if !ok {
		return 0, 0, false
	}
	value := c.Value & mask(cw)
	if signed && width > cw && (value>>uint(cw-1))&1 == 1 {
		value |= ^mask(cw)
	}
	return value & mask(width), cw, true
}

// Context-dependent literals may take the width of their peer. A compound
// expression without a known type cannot silently take a narrower peer's.
func contextualScalar(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.BlockExpression:
		return contextualScalar(e.Result())
	case *ast.MatchExpression:
		for _, arm := range e.Arms {
			if !contextualScalar(arm.Body) {
				return false
			}
		}
		return len(e.Arms) > 0
	default:
		return typechecker.IsLiteralOnlyExpression(expr)
	}
}

// contextTypedReason is why a body with a context-typed operand is not
// lowered.
const contextTypedReason = "a conditional or block operand the checker types by its context (the checker's types are not attached)"

// contextTyped reports an operand whose type the checker takes from the
// expected type of its context rather than from the operand itself: a
// conditional, match, or block (typechecker.checkMatchExpressionContext
// returns the expected type; its arms widen one by one), reached through
// the operators that hand their own expected type down — negation and
// complement, and the left operand of an arithmetic, bitwise, or shift
// operator (the right one when the left is built of literals, which is
// then checked second). Without the checker's record of that type the
// arms' own type is a guess: `-(b ? a | a)` over u8 in a u16 result is
// negated at 16 bits, and at 8 bits it is another value. An operation over
// such an operand that would be lowered narrower than its context is
// therefore not lowered at all. With the checker's types attached the
// record answers and nothing is context-typed here.
func (lo *oakLowering) contextTyped(expr ast.Expression) bool {
	if lo.checkedTypes != nil {
		if _, recorded := lo.checkedScalar(expr); recorded {
			return false
		}
	}
	switch e := expr.(type) {
	case *ast.MatchExpression:
		return true
	case *ast.BlockExpression:
		result := e.Result()
		return result != nil && lo.contextTyped(result)
	case *ast.PrefixExpression:
		return (e.Operator == "-" || e.Operator == "^") && lo.contextTyped(e.Right)
	case *ast.InfixExpression:
		switch e.Operator {
		case "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>":
			if typechecker.IsLiteralOnlyExpression(e.Left) && !typechecker.IsLiteralOnlyExpression(e.Right) {
				return lo.contextTyped(e.Right)
			}
			return lo.contextTyped(e.Left)
		}
	}
	return false
}

func typedComposite(expr ast.Expression) bool {
	switch expr.(type) {
	case *ast.BlockExpression, *ast.MatchExpression:
		return !contextualScalar(expr)
	}
	return false
}

// checkedScalar gives the representation the checker chose for this exact
// expression, including the result of a match with local pattern bindings.
func (lo *oakLowering) checkedScalar(expr ast.Expression) (oakType, bool) {
	switch typ := lo.checkedTypes.CheckedExpressionType(expr).(type) {
	case *typechecker.PrimitiveType:
		width, signed, ok := contractBits(&ast.Identifier{Value: typ.Name})
		return oakType{kind: oakScalar, width: width, signed: signed, float: typ.Name == "f32" || typ.Name == "f64"}, ok
	case *typechecker.BoolType:
		return oakType{kind: oakScalar, width: 1}, true
	}
	return oakType{}, false
}

// CheckedTypeSpelling spells what the Oak side reads of the checker's
// record for one expression (checkedScalar: the width, the signedness, and
// whether it is a float), "" where it reads nothing — the node has no
// entry, or its type is not a scalar the Oak side models. A verdict over a
// function with checked types attached (Function.CheckedTypes) depends on
// these readings and on nothing else of the record, so a cache of verdicts
// keys them (compiler/verdict_cache.go).
func CheckedTypeSpelling(types *typechecker.TypeEnvironment, expr ast.Expression) string {
	if types == nil || expr == nil {
		return ""
	}
	typ, ok := (&oakLowering{checkedTypes: types}).checkedScalar(expr)
	if !ok {
		return ""
	}
	sign, class := "u", "int"
	if typ.signed {
		sign = "s"
	}
	if typ.float {
		class = "float"
	}
	return fmt.Sprintf("%s%d%s", sign, typ.width, class)
}

// valueContract reads a value's representation. A comparison expression
// produces Bool even though its own two operands are compared more widely.
func (lo *oakLowering) valueContract(expr ast.Expression) (int, bool, bool) {
	if lo.checkedTypes != nil {
		if typ, ok := lo.checkedScalar(expr); ok {
			return typ.width, typ.signed, true
		}
	}
	if infix, ok := expr.(*ast.InfixExpression); ok {
		if _, compare := oakComparisons[infix.Operator]; compare || infix.Operator == "&&" || infix.Operator == "||" {
			return 1, false, true
		}
	}
	return lo.operandContract(expr)
}

// operandContract reads an operation's promoted operand type. Type
// discovery inspects declarations and checker results without executing
// the expressions in the operation.
func (lo *oakLowering) operandContract(expr ast.Expression) (int, bool, bool) {
	switch e := expr.(type) {
	case *ast.Boolean, *ast.QuantifierExpression:
		return 1, false, true
	case *ast.BlockExpression:
		if typ, ok := lo.checkedScalar(e); ok {
			return typ.width, typ.signed, true
		}
		if result := e.Result(); result != nil {
			return lo.blockTypeScope(e).valueContract(result)
		}
	case *ast.MatchExpression:
		if typ, ok := lo.checkedScalar(e); ok {
			return typ.width, typ.signed, true
		}
		// Raw assembler fixtures have no checker table. Read the common
		// arm type only when each typed arm agrees and has no bindings.
		var width int
		var signed bool
		for _, arm := range e.Arms {
			switch pat := arm.Pattern.(type) {
			case *ast.BindingPattern:
				return 0, false, false
			case *ast.VariantPattern:
				if _, bound := pat.Payload.(*ast.BindingPattern); bound {
					return 0, false, false
				}
			}
			w, sign, known := lo.valueContract(arm.Body)
			if !known {
				if contextualScalar(arm.Body) {
					continue
				}
				return 0, false, false
			}
			if width != 0 && (width != w || signed != sign) {
				return 0, false, false
			}
			width, signed = w, sign
		}
		return width, signed, width != 0
	case *ast.Identifier:
		if local, isLocal := lo.locals[e.Value]; isLocal {
			return local.width, local.signed, true
		}
		if w, isParam := lo.params[e.Value]; isParam {
			return w, lo.signed[e.Value], true
		}
		if c, isConst := lo.constants[e.Value]; isConst {
			if w, signed, ok := contractBits(&ast.Identifier{Value: c.Type}); ok {
				return w, signed, true
			}
		}
	case *ast.IndexExpression:
		if lo.aggregateChain(e) {
			if typ, ok := lo.aggregatePlaceType(e); ok && typ.kind == oakScalar {
				return typ.width, typ.signed, true
			}
			return 0, false, false
		}
		if ident, isIdent := e.Left.(*ast.Identifier); isIdent && !e.Dot {
			if contract, isSpan := lo.spans[ident.Value]; isSpan {
				return contract.elemWidth, contract.signed, true
			}
		}
		// A field of a record span's element: the leaf's own contract, so
		// a comparison of two of them has a width (`s[d].a[i].x <
		// s[d].a[j].x`, the overlap test of a scene).
		if width, signed, isLeaf := lo.recordSpanLeafContract(e); isLeaf {
			return width, signed, true
		}
	case *ast.InfixExpression:
		// Operands of one signedness and two widths promote to the wider
		// (docs/spec/20-types.md section 11.1), and the operator works at
		// that width: `a < b` over i32 and i64 compares 64-bit values. The
		// left operand's contract alone compared at 32 bits. A shift keeps
		// its left operand's type; the count's width does not widen it.
		// An operand without a contract takes its peer's only when it is
		// built of literals, which the checker types by the peer. Any
		// other operand of unknown type leaves the operation's width
		// unknown: taking the peer's computed `i8_trunc_i16(a) *
		// i16_trapping_add(a, a)` at 8 bits.
		lw, ls, lok := lo.valueContract(e.Left)
		if !lok && !contextualScalar(e.Left) {
			return 0, false, false
		}
		if e.Operator == "<<" || e.Operator == ">>" {
			if lok {
				return lw, ls, true
			}
			return lo.valueContract(e.Right)
		}
		rw, rs, rok := lo.valueContract(e.Right)
		if !rok && !contextualScalar(e.Right) {
			return 0, false, false
		}
		switch {
		case lok && rok && rw > lw:
			return rw, rs, true
		case lok:
			return lw, ls, true
		case rok:
			return rw, rs, true
		}
	case *ast.PrefixExpression:
		// `!x` is Bool; `-x` and `^x` have their operand's contract, so
		// `f64_round_i64(-n)` converts a signed 64-bit source.
		if e.Operator == "!" {
			return 1, false, true
		}
		return lo.valueContract(e.Right)
	case *ast.InvocationExpression:
		if _, isLen := lo.spanLength(e); isLen {
			return 32, false, true
		}
		if member, isSimd := simdMember(e); isSimd {
			// Bool for any/all, u32 for movemask, the mask helpers' width; a
			// vector-valued operation has no scalar contract.
			if w, isScalar := simdScalarWidth(member); isScalar {
				return w, false, true
			}
			return 0, false, false
		}
		if ident, isIdent := e.Function.(*ast.Identifier); isIdent && ident.Value == "len" && len(e.Arguments) == 1 && lo.aggregateChain(e.Arguments[0]) {
			return 32, false, true
		}
		// A call to a program function has its return type's width; an
		// instruction function its member's; a conversion or constructor
		// its target's; a float intrinsic its operands' (Bool for the
		// classifiers and total_order).
		if ident, isIdent := e.Function.(*ast.Identifier); isIdent {
			if callee, known := lo.functions[ident.Value]; known {
				// An aggregate or unit result has no scalar contract, even
				// when this call has exactly one scalar argument.
				return contractBits(callee.ReturnType)
			}
			// A construction of a refinement has its base's width, whatever
			// the refinement is called: `u8: type = u32 where value > 5`
			// makes `u8(x)` a u32, and read by its spelling the call was 8
			// bits wide where lower gave it the base's value. The checker
			// marks the call; one it marks that has no guard here has no
			// contract.
			if guard, isGuard := lo.guardOf(e); isGuard && len(e.Arguments) == 1 {
				return contractBits(guard.Base)
			}
			if lo.refinementCall(e) {
				return 0, false, false
			}
			if target, op, _, isConv := typechecker.ConversionParts(ident.Value); isConv {
				if op == "checked" {
					return 0, false, false // a Result[target, Overflow] (checkedValue)
				}
				if w, signed, ok := contractBits(&ast.Identifier{Value: target}); ok {
					return w, signed, true
				}
			}
			if w, signed, ok := contractBits(ident); ok && len(e.Arguments) == 1 {
				return w, signed, true
			}
			if prim, op, _, isArithmetic := typechecker.ArithmeticParts(ident.Value); isArithmetic && len(e.Arguments) == 2 {
				// The saturating and trapping forms yield the named type
				// (docs/spec/20-types.md section 11.1a); the checked form
				// a Result.
				if op == "checked" {
					return 0, false, false
				}
				return contractBits(&ast.Identifier{Value: prim})
			}
			if typechecker.FloatIntrinsicName(ident.Value) {
				switch ident.Value {
				case "is_nan", "is_finite", "is_infinite", "is_normal", "total_order":
					return 1, false, true
				}
				return lo.floatArgumentWidth(e, 0), false, true
			}
		}
		if _, w, isInstruction := instructionFunction(e); isInstruction {
			return w, false, true
		}
		if _, w, isInstruction := binaryInstructionFunction(e); isInstruction {
			return w, false, true
		}
		if len(e.Arguments) == 1 {
			return lo.operandContract(e.Arguments[0])
		}
	}
	return 0, false, false
}

// refinementCall reports a construction of a refinement: a call the
// checker marked as one, or one whose name is among the program's
// refinements where the decider handed them over (guards). Such a call is
// never read by its spelling: a refinement may carry a primitive's name.
func (lo *oakLowering) refinementCall(call *ast.InvocationExpression) bool {
	if call.CheckedBinding == ast.CallRefinement {
		return true
	}
	if lo == nil {
		return false
	}
	_, isGuard := lo.guardOf(call)
	return isGuard
}

// guardOf is the guard of the refinement a call constructs, where the
// decider handed the program's refinements over. The checker's binding
// decides where the call carries one: a call it bound to the builtin
// (ast.CallIntrinsic) is the builtin's, whatever is declared under its
// name, so `u8(0)` that the compiler wrote for a derived check beside
// `u8: type = u16 where value > 5` is no construction and has no trap.
// A call without a binding, in a body handed over as text, is read by
// its name among the guards, after the program's functions.
func (lo *oakLowering) guardOf(call *ast.InvocationExpression) (Guard, bool) {
	ident, isIdent := call.Function.(*ast.Identifier)
	if !isIdent || lo == nil || call.CheckedBinding == ast.CallIntrinsic {
		return Guard{}, false
	}
	if _, isFunction := lo.functions[ident.Value]; isFunction {
		return Guard{}, false
	}
	if guard, isGuard := lo.guards[ident.Value]; isGuard {
		return guard, true
	}
	return lo.unitGuard(ident.Value)
}

// unitGuard is the guard of a refinement the unit's program declares, for
// the unit verifier (docs/spec/94-assembler.md §9, "A refinement's
// construction in a unit"): a declaration `Name: type = Base where pred`
// without type parameters, whose one variant's payload is the base. The
// theorem decider is handed its guards and does not read this.
func (lo *oakLowering) unitGuard(name string) (Guard, bool) {
	if !lo.unitConstructions {
		return Guard{}, false
	}
	decl := lo.adts[name]
	if decl == nil || decl.Refinement == nil || len(decl.TypeParams) != 0 || len(decl.Variants) != 1 || decl.Variants[0].Payload == nil {
		return Guard{}, false
	}
	return Guard{Base: decl.Variants[0].Payload, Predicate: decl.Refinement}, true
}

// boolConditional recognizes the two-armed Bool match the front end
// produces for `cond ? a | b`: literal true/false patterns, or one literal
// and a trailing wildcard.
func boolConditional(match *ast.MatchExpression) (whenTrue, whenFalse ast.Expression, ok bool) {
	if match.Scrutinee == nil || len(match.Arms) != 2 {
		return nil, nil, false
	}
	for i, arm := range match.Arms {
		switch pattern := arm.Pattern.(type) {
		case *ast.LiteralPattern:
			boolLit, isBool := pattern.Value.(*ast.Boolean)
			if !isBool {
				return nil, nil, false
			}
			if boolLit.Value {
				whenTrue = arm.Body
			} else {
				whenFalse = arm.Body
			}
		case *ast.WildcardPattern:
			if i != 1 {
				return nil, nil, false
			}
			if whenTrue == nil {
				whenTrue = arm.Body
			} else {
				whenFalse = arm.Body
			}
		default:
			return nil, nil, false
		}
	}
	return whenTrue, whenFalse, whenTrue != nil && whenFalse != nil
}

// --- witnesses -----------------------------------------------------------

// witnessInputs is the deterministic evaluation set: boundary values and a
// seeded generator, at full width, over every parameter.
func witnessInputs(params []string, widths map[string]int) []map[string]uint64 {
	var inputs []map[string]uint64
	boundary := func(w int) []uint64 {
		m := mask(w)
		values := []uint64{0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 127, 128, 255, 256, m - 1, m, m >> 1, (m >> 1) + 1}
		if w == 32 || w == 64 {
			// A parameter of a float's width may be one: ordinary values,
			// signed zeros, an infinity, and a NaN beside the patterns.
			values = append(values, floatWitnessValues(w)...)
		}
		for i := range values {
			values[i] &= m // a witness is a value of the parameter's width
		}
		return values
	}
	if len(params) == 0 {
		return []map[string]uint64{{}}
	}
	first := boundary(widths[params[0]])
	for _, a := range first {
		if len(params) == 1 {
			inputs = append(inputs, map[string]uint64{params[0]: a})
			continue
		}
		for _, b := range boundary(widths[params[1]]) {
			env := map[string]uint64{params[0]: a, params[1]: b}
			for _, extra := range params[2:] {
				env[extra] = (a ^ b) & mask(widths[extra])
			}
			inputs = append(inputs, env)
		}
	}
	seed := uint64(0x9E3779B97F4A7C15)
	for i := 0; i < 256; i++ {
		env := map[string]uint64{}
		for _, name := range params {
			seed ^= seed << 13
			seed ^= seed >> 7
			seed ^= seed << 17
			env[name] = seed & mask(widths[name])
		}
		inputs = append(inputs, env)
	}
	return inputs
}

// Verify checks one asm function against its Oak fallback body. A record
// result of two register chunks (9 to 16 bytes) is verified chunk by
// chunk — x0 then x1 (a0 then a1) — each run of the paths delivering one
// chunk against the same chunk packed from the Oak body's value; the
// verdict is proof only when both are proven, otherwise the first that
// is not.
func Verify(fn *Function, sig *ast.FunctionStatement, oakBody ast.Expression) Verdict {
	// The spelling rules that fire are recorded for this run alone, among
	// whatever verifications run beside it (asm/rules.go).
	var verdict Verdict
	var readWork int64
	readExhausted := false
	rules := recordRules(func() {
		verdict = verifyUnit(fn, sig, oakBody)
		if run := currentRuleRun(); run != nil {
			readWork, readExhausted = run.spanReadWork, run.spanReadExhausted
		}
	})
	verdict.Rules = rules
	if os.Getenv("OAK_VERIFY_READ_WORK") != "" && fn != nil {
		// A profiling aid: what one verification's span readers built.
		fmt.Fprintf(os.Stderr, "verify %s: span read work %d of %d (exhausted=%v)\n", fn.Name, readWork, spanReadWorkLimit, readExhausted)
	}
	if readExhausted && fn != nil {
		// The readers stopped building: what was compared after that is
		// not the body's memory, so no verdict is drawn from it, a
		// disagreement no more than a proof.
		return Verdict{Kind: VerdictTrusted, Callees: verdict.Callees, Rules: verdict.Rules,
			Message: fmt.Sprintf("asm unit %s: not verified (the reads of span memory exceeded the verifier's allowance of %d conditionals) — trusted per docs/spec/94-assembler.md §5", fn.Name, spanReadWorkLimit)}
	}
	if verdict.Kind == VerdictProven && !verdict.orderingDecided && fn != nil && reachesOrdering(oakBody, fn.Callees) {
		// A body that reaches an atomic fence or an ordered atomic access
		// is proven only once its barriers and the strength of its
		// accesses were decided (verifyOrdering).
		verdict = Verdict{Kind: VerdictTrusted, Callees: verdict.Callees, Rules: verdict.Rules,
			Message: fmt.Sprintf("asm unit %s: not verified (atomic fences or ordered atomic accesses on a path that does not decide them) — trusted per docs/spec/94-assembler.md §5", fn.Name)}
	}
	if verdict.Kind == VerdictProven && len(verdict.SystemEffects) == 0 && hasSystemEffects(fn, oakBody) {
		// A body with system instructions is proven only through the
		// event model (verifySystemEffects, which names the events): a
		// verdict that reached proof by another way decided nothing about
		// them, and "unknown" is not proof.
		verdict = Verdict{Kind: VerdictTrusted, Callees: verdict.Callees, Rules: verdict.Rules,
			Message: fmt.Sprintf("asm unit %s: not verified (system instructions on a path the system-effect model does not decide) — trusted per docs/spec/94-assembler.md §5", fn.Name)}
	}
	if fn != nil {
		// No proof path stands without the two-way trap-domain admission.
		verdict = requireTrapAdmission(fn.Name, verdict)
	}
	if verdict.Kind == VerdictProven {
		verdict.Message += rulesNote(verdict.Rules)
	}
	return verdict
}

// verifyUnit is Verify without the record of the rules used.
func verifyUnit(fn *Function, sig *ast.FunctionStatement, oakBody ast.Expression) Verdict {
	if fn == nil {
		return Verdict{Kind: VerdictTrusted, Message: "unsupported native verifier function: nil"}
	}
	if _, ok := verifierISAFor(fn.Arch); !ok {
		// Verification cannot silently interpret an unknown ISA as ARM64.
		// Trusted is a refusal to prove, never a proof verdict.
		return Verdict{Kind: VerdictTrusted, Message: fmt.Sprintf("unsupported native verifier architecture %q", fn.Arch)}
	}
	if only := os.Getenv("OAK_VERIFY_ONLY"); only != "" && !verifyOnlyNames(only, fn.Name) {
		// A diagnostic switch: one function verified, every other unit
		// trusted without a look (its verdict is never cached).
		return Verdict{Kind: VerdictTrusted, Message: "skipped under OAK_VERIFY_ONLY"}
	}
	if os.Getenv("OAK_VERIFY_TRACE") != "" {
		started := time.Now()
		defer func() {
			fmt.Fprintf(os.Stderr, "verify %s: %s\n", fn.Name, time.Since(started).Round(time.Millisecond))
		}()
	}
	// Check the declared source even when an optimization supplies a
	// rewritten body. Both proof shortcuts and concrete fallback runs use
	// the native primitive spellings for width and conversion.
	refinement := NativePrimitiveRefinement(sig, fn.Callees, fn.ADTs)
	if refinement == "" && sig != nil && oakBody != sig.Body {
		refinement = NativePrimitiveRefinement(oakBody, fn.Callees, fn.ADTs)
	}
	if refinement != "" {
		return Verdict{Kind: VerdictTrusted, Message: fmt.Sprintf("asm unit %s: native verification does not model the refinement %s shadowing a primitive", fn.Name, refinement)}
	}
	if verdict, ok := verifyScalarTailStep(fn, sig, oakBody); ok {
		return verdict
	}
	if shape, isVector := vectorShape(sig.ReturnType); isVector {
		return verifyVectorResult(fn, sig, oakBody, shape)
	}
	if _, chunks, isComposite := resultComposite(fn, sig); isComposite && chunks >= 2 {
		first := verifyChunk(fn, sig, oakBody, 0)
		if first.Kind == VerdictMismatch || first.Kind == VerdictTrusted {
			return first
		}
		if chunks > 2 {
			// Returned through memory: the one run delivered and decided
			// every word (verifyChunk, exec.resultChunks).
			if first.Kind == VerdictProven {
				first.Message += fmt.Sprintf(" (all %d result chunks)", chunks)
			}
			return first
		}
		// Two register chunks (x0 then x1): each verified in its own run.
		var second Verdict
		for k := 1; k < chunks; k++ {
			second = verifyChunk(fn, sig, oakBody, k)
			if second.Kind != VerdictProven {
				return second
			}
		}
		if first.Kind != VerdictProven {
			return first
		}
		// Each chunk's run decided the trap domain of the one body.
		return verdictWithCallees(
			Verdict{Kind: VerdictProven, Message: first.Message + " (both result chunks)", trapsAdmitted: first.trapsAdmitted && second.trapsAdmitted, orderingDecided: first.orderingDecided && second.orderingDecided},
			first.Callees, second.Callees,
		)
	}
	return verifyChunk(fn, sig, oakBody, 0)
}

// machineTrapsWhereOakYields runs the machine on witness inputs and, on
// one where it traps, runs the Oak body's witness lowering: a run that
// yields a value without noting a trap of its own (a failed bounds check,
// a zero divisor, a shift count at the width, a failed assert — addTrap
// on a witness run) is the mismatch. Inputs on which the Oak run fails
// for any other reason (a construct outside the subset) say nothing.
// The machine runs concretely (a witness run of the executor, its loops
// unrolled on the input) rather than by evaluating the symbolic trap
// condition, whose loop symbols have no value on an input. Bounded: the
// machine's runs are cheap, the Oak run is not.
//
// The inputs are trapWitnessInputs: the input a refuted trap obligation
// named, the grid, and the edges, each of the last two under the budget.
func machineTrapsWhereOakYields(fn *Function, sig *ast.FunctionStatement, oakBody ast.Expression, chunk int, hasResult bool, named map[string]uint64) (map[string]uint64, bool) {
	evaluated, runs := 0, 0
	inputs, gridFrom, edgesFrom, contentsFrom := trapWitnessInputs(fn, sig, named)
	for at, env := range inputs {
		if at == gridFrom || at == edgesFrom || at == contentsFrom {
			evaluated, runs = 0, 0
		}
		if evaluated >= trapWitnessBudget || runs >= trapWitnessRuns {
			if at < contentsFrom {
				continue // on to the next part
			}
			break
		}
		evaluated++
		asmValue, _, _, okA := executeBodyChunk(fn, sig, env, 0, chunk)
		if !okA || asmValue != trapPath {
			continue
		}
		concrete := prepareLowering(fn, sig, env)
		concrete.resultChunk = chunk
		if !concrete.inDomain(env) {
			continue
		}
		runs++
		if os.Getenv("OAK_VERIFY_TRACE") != "" {
			fmt.Fprintf(os.Stderr, "trap witness %s %s: the machine traps; running the Oak body\n", fn.Name, describeEnvSorted(env))
		}
		var okO bool
		var reasonO string
		if hasResult {
			_, _, reasonO, okO = concrete.resultTerm(fn, sig, oakBody)
		} else {
			reasonO, okO = concrete.lowerUnitBody(oakBody)
		}
		if os.Getenv("OAK_VERIFY_TRACE") != "" {
			fmt.Fprintf(os.Stderr, "trap witness %s %s: oak ok=%v %q trapped=%v\n", fn.Name, describeEnvSorted(env), okO, reasonO, concrete.witnessTrapped)
		}
		if okO && !concrete.witnessTrapped {
			return env, true
		}
	}
	return nil, false
}

// witnessBound checks an index against the current span's extent. A root
// table has its declared length and a caller-provided span has len(v).
// A callee's parameter that aliases a table whole (no derived extent) has
// the table's length too: the count is the declaration's, looked up by the
// alias's root and never by the parameter's own spelling, so the bound
// agrees with the constant the machine passes as the ABI length
// (summarizeCallAt) without being read from it.
func (lo *oakLowering) witnessBound(name string) *term {
	if length, isTable := lo.tableLens[lo.spanRoot(name)]; isTable && lo.spanLen[name] == nil {
		return constTerm(uint64(length), 32)
	}
	return lo.spanLenTerm(name, 32)
}

// trapWitnessInputs are the inputs a trap witness runs both sides on,
// in four parts: the input a refuted trap obligation named, where one
// did; the grid (loopWitnessInputs) from gridFrom; the edges of each
// integer parameter's type and the body's constants from edgesFrom; and
// the inputs that name another memory from contentsFrom
// (docs/spec/94-assembler.md §9, "The inputs of a trap witness").
//
// The named input is the decision's model of its two terms, so it is a
// witness only once both sides ran on it. It is laid over an input of
// the grid, taking the names the grid binds (the scalars and the span
// lengths), so the run is of the same kind as the grid's; an element or
// a package cell the model chose is not carried, and the run then says
// what it says under the fixed memory.
//
// The edges come one value at a time across the parameters (the edges of
// every parameter's type, then each constant) on one input of the grid
// before the next, where the loop witness has them parameter by
// parameter: the budget here is a count of runs, and a count spent on
// the first parameter's constants would leave the second its grid alone.
func trapWitnessInputs(fn *Function, sig *ast.FunctionStatement, named map[string]uint64) (inputs []map[string]uint64, gridFrom, edgesFrom, contentsFrom int) {
	grid := loopWitnessInputs(fn, sig)
	if len(grid) != 0 && len(named) != 0 {
		env := make(map[string]uint64, len(grid[0]))
		carried := false
		for name, value := range grid[0] {
			if chosen, isNamed := named[name]; isNamed {
				value, carried = chosen, true
			}
			env[name] = value
		}
		for _, upper := range narrowUpperBits(fn, sig) {
			if _, isNamed := named[upper]; isNamed {
				carried = true // the bits alone may be what the obligation chose
			}
		}
		if carried {
			inputs = append(inputs, env)
		}
	}
	gridFrom = len(inputs)
	inputs = append(inputs, grid...)
	edgesFrom = len(inputs)
	edges := witnessEdges(fn, sig, grid)
	sort.SliceStable(edges, func(i, j int) bool {
		a, b := edges[i], edges[j]
		if a.template != b.template {
			return a.template < b.template
		}
		if a.value != b.value {
			return a.value < b.value
		}
		return a.param < b.param
	})
	for _, edge := range edges {
		inputs = append(inputs, edge.env)
	}
	// Last the inputs that name a memory other than the fixed one
	// (witnessContentInputs), as the loop witness runs them: a bound or
	// an assert that turns on two spans being equal, or on a zero
	// element, is taken one way on the fixed memory.
	contentsFrom = len(inputs)
	inputs = append(inputs, witnessContentInputs(grid)...)
	// The register bits above a narrow argument (upperBitsName) are an
	// input of the machine's side: left out, the machine's run is not
	// concrete, its compare of the whole register does not decide, and a
	// trap behind it is not seen. They are zero on every input but the
	// named one, which carries the bits the refuted obligation chose.
	for _, upper := range narrowUpperBits(fn, sig) {
		for at, env := range inputs {
			if _, bound := env[upper]; bound {
				continue
			}
			env[upper] = 0
			if chosen, isNamed := named[upper]; isNamed && at < gridFrom {
				env[upper] = chosen
			}
		}
	}
	return inputs, gridFrom, edgesFrom, contentsFrom
}

// narrowUpperBits names the unspecified register bits of each narrow
// scalar parameter, as executeBodyChunk declares them: AArch64 alone, an
// integer below 32 bits that is not a Bool.
func narrowUpperBits(fn *Function, sig *ast.FunctionStatement) []string {
	if fn.Arch == ArchRV64 {
		return nil
	}
	var names []string
	for _, param := range sig.Parameters {
		if param == nil || param.Name == nil || typeText(param.Type) == "Bool" {
			continue
		}
		if comp, isComposite := fn.Composites[typeText(param.Type)]; isComposite && len(comp.Fields) > 0 {
			continue
		}
		if _, _, isSpan := spanShape(param.Type); isSpan {
			continue
		}
		if bits, _, ok := contractBits(param.Type); ok && bits < 32 {
			names = append(names, upperBitsName(param.Name.Value))
		}
	}
	return names
}

// trapWitnessBudget bounds the witness inputs the machine runs on,
// trapWitnessRuns the Oak witness runs among them, for a body without
// data-dependent loops (a body with them runs every witness input in
// verifyLoops, where the same check applies).
const (
	trapWitnessBudget = 48
	trapWitnessRuns   = 6
)

// describeEnvSorted is describeEnv over every name of env, sorted.
func describeEnvSorted(env map[string]uint64) string {
	names := make([]string, 0, len(env))
	for name := range env {
		names = append(names, name)
	}
	sort.Strings(names)
	return describeEnv(names, env)
}

// verifyChunk is Verify for one result chunk (0 for a scalar or a
// one-chunk record). It first tries Tier 1 compositional verification where
// every pure finite callee is summarized as an uninterpreted application so
// verification scales O(1) per function along deep call chains; if Tier 1 does
// not prove or refute (for example when an optimization relies on a small
// callee's body or a concrete mismatch needs witnessing), it falls back to
// Tier 2 with the standard call-expansion policy.
func verifyChunk(fn *Function, sig *ast.FunctionStatement, oakBody ast.Expression, chunk int) Verdict {
	verdict, exec := verifyChunkSingle(fn, sig, oakBody, chunk, true)
	if verdict.Kind == VerdictProven || verdict.Kind == VerdictMismatch || exec == nil || len(exec.appliedCallees) == 0 {
		return verdict
	}
	fallback, _ := verifyChunkSingle(fn, sig, oakBody, chunk, false)
	return fallback
}

func verifyChunkSingle(fn *Function, sig *ast.FunctionStatement, oakBody ast.Expression, chunk int, abstractAllPure bool) (result Verdict, exec *pathExecutor) {
	verdict, exec := verifyChunkJoiningWithMode(fn, sig, oakBody, chunk, false, abstractAllPure)
	// Also covers a deferred span-memory decision: no later Proven return
	// may bypass the independent trap-domain obligation.
	defer func() {
		result = verifyTrapDomain(fn, sig, oakBody, exec, result)
		// In Tier 1, machineTrapsWhereOakYields was deferred until after
		// verifyTrapDomain: if the proof succeeded, machineTrap => oakTrap is
		// formally established and no concrete trap counterexample can exist.
		// If it did not prove and there are no abstracted callees (so Tier 2
		// will not re-run), check concrete trap witnesses now.
		// An input the refuted obligation named is run in either tier:
		// the grid and the edges may not hold it (a constant only the
		// machine compares with).
		if result.Kind != VerdictProven && result.Kind != VerdictMismatch &&
			exec != nil && exec.trap != nil && len(exec.loops) == 0 &&
			((abstractAllPure && len(exec.appliedCallees) == 0) || result.counterexample != nil) {
			if env, found := machineTrapsWhereOakYields(fn, sig, oakBody, chunk, exec.hasResult, result.counterexample); found {
				result = Verdict{Kind: VerdictMismatch, Message: fmt.Sprintf("asm unit %s disagrees with its Oak body at %s: the machine traps where Oak yields a value", fn.Name, describeWitness(sortedNames(env), env))}
			}
		}
		// The system effects are decided last, over a body whose values,
		// memory and trap domain are proven (asm/system_effects.go).
		result = verifySystemEffects(fn, sig, oakBody, exec, result)
	}()
	if verdict.Kind == VerdictWitnessed && strings.Contains(verdict.Message, "(the span ") {
		// The span memories were not proven equal with every path run to
		// its end: a store past a conditional is then logged once per path
		// (mergeWrites keeps one copy of a store both paths make afresh,
		// but not of one whose value reads the memory each path left), the
		// log doubles at every conditional, and the two logs do not align
		// (alignedWrites) — the whole memory at a symbolic index goes to
		// the diagrams, which a handful of symbolic-index reads exhaust.
		// Merging the paths at their joins shapes the log as the Oak side
		// shapes its own — one guarded store per conditional arm, later
		// stores once over the merged memory — and the logs align write by
		// write: the prover's protocol_line_done proves in a tenth of a
		// second where the memory decision spent seconds and failed. The
		// first run stands when the second proves nothing more.
		if os.Getenv("OAK_VERIFY_TRACE") != "" {
			fmt.Fprintf(os.Stderr, "verify %s: the span memories were not proven; running again merging at the joins\n", fn.Name)
		}
		if joined, joinedExec := verifyChunkJoiningWithMode(fn, sig, oakBody, chunk, true, abstractAllPure); joined.Kind == VerdictProven || joined.Kind == VerdictMismatch {
			exec = joinedExec
			return joined, exec
		}
		if exec != nil && exec.deferredSpans != nil {
			// The first run left its memory decision (the logs differed
			// in length) for after the joined run: decided now.
			return verdictWithCallees(exec.deferredSpans(), exec.summarized), exec
		}
	}
	return verdict, exec
}

// verifyChunkJoining is verifyChunk with the paths run to their ends
// (joins false: the fold along the fork tree, executeBodyChunk) or merged
// at their joins (executeBodyChunkJoining).
func verifyChunkJoining(fn *Function, sig *ast.FunctionStatement, oakBody ast.Expression, chunk int, joins bool) (Verdict, *pathExecutor) {
	return verifyChunkJoiningWithMode(fn, sig, oakBody, chunk, joins, false)
}

func verifyChunkJoiningWithMode(fn *Function, sig *ast.FunctionStatement, oakBody ast.Expression, chunk int, joins, abstractAllPure bool) (Verdict, *pathExecutor) {
	var asmTerm *term
	var exec *pathExecutor
	var reason string
	var ok bool
	if joins {
		asmTerm, exec, reason, ok = executeBodyChunkJoiningWithMode(fn, sig, nil, 0, chunk, true, abstractAllPure)
	} else {
		asmTerm, exec, reason, ok = executeBodyChunkWithMode(fn, sig, nil, 0, chunk, abstractAllPure)
	}
	if ok && exec != nil && exec.joins == nil {
		exec.deferMemory = true
	}
	verdict := verifyExecution(fn, sig, oakBody, chunk, asmTerm, exec, reason, ok)
	return verdict, exec
}

// verifyExecution decides one execution of the body against the Oak body.
func verifyExecution(fn *Function, sig *ast.FunctionStatement, oakBody ast.Expression, chunk int, asmTerm *term, exec *pathExecutor, reason string, ok bool) Verdict {
	return verifyExecutionWithApplications(fn, sig, oakBody, chunk, asmTerm, exec, reason, ok, false)
}

func verifyExecutionWithApplications(fn *Function, sig *ast.FunctionStatement, oakBody ast.Expression, chunk int, asmTerm *term, exec *pathExecutor, reason string, ok, expandCalls bool) Verdict {
	if !ok {
		return Verdict{Kind: VerdictTrusted, Message: fmt.Sprintf("asm unit %s: not verified (%s) — trusted per docs/spec/94-assembler.md §5", fn.Name, reason)}
	}
	if asmTerm == trapPath {
		return Verdict{Kind: VerdictTrusted, Message: fmt.Sprintf("asm unit %s: not verified (every path traps) — trusted per docs/spec/94-assembler.md §5", fn.Name)}
	}
	lowering := prepareLowering(fn, sig, nil)
	exec.oakSide = lowering // what the ordering and the fences are decided against
	lowering.expandCallApplications = expandCalls || len(exec.appliedCallees) == 0
	lowering.allowedApplications = exec.appliedCallees
	lowering.abstractAllPureCalls = exec.abstractAllPureCalls
	lowering.pureMemo = exec.pureMemo
	lowering.resultChunk = chunk
	lowering.machineTrap = exec.trap
	for _, event := range exec.loops {
		if event.forceSource {
			if lowering.forceLoopEvents == nil {
				lowering.forceLoopEvents = map[int]bool{}
			}
			lowering.forceLoopEvents[event.index] = true
		}
	}
	// Loop admission needs path-conditioned source traps in the root,
	// header, and body scopes, not just concrete witness runs.
	lowering.trapDomainTracked = len(exec.loops) != 0
	if exec.notes != nil {
		lowering.shiftGuardMax = exec.notes.shiftGuardMax
	}
	for name, width := range exec.freshSyms {
		lowering.fresh[name] = width // a summarized call's unspecified result bits
	}
	// A tail-recursive body is the loop it compiles to (docs/spec/85-discipline.md).
	if loop, isTail := tailRecursionAsLoop(sig, oakBody); isTail {
		oakBody = loop
	}
	// The machine trapped on some inputs; those leave the domain on the
	// claim that Oak traps there too. Witness inputs check the claim: an
	// input on which the machine traps and the Oak body yields a value is
	// a mismatch (a speculated arm whose guard trapped, say), not an
	// exclusion. Surviving non-loop proofs also require verifyTrapDomain's
	// independent symbolic implication. A body with data-dependent loops
	// runs every witness input in verifyLoops, where the same check applies.
	trapClaim := func() (Verdict, bool) {
		if exec.trap == nil || exec.abstractAllPureCalls || len(exec.loops) > 0 || len(lowering.loops) > 0 {
			return Verdict{}, false
		}
		if env, found := machineTrapsWhereOakYields(fn, sig, oakBody, chunk, exec.hasResult, nil); found {
			return Verdict{Kind: VerdictMismatch, Message: fmt.Sprintf("asm unit %s disagrees with its Oak body at %s: the machine traps where Oak yields a value", fn.Name, describeWitness(sortedNames(env), env))}, true
		}
		return Verdict{}, false
	}
	if !exec.hasResult {
		// A unit function that writes package state: the cells are the
		// whole comparison.
		if reason, ok := lowering.lowerUnitBody(oakBody); !ok {
			return Verdict{Kind: VerdictTrusted, Message: fmt.Sprintf("asm unit %s: not verified (the Oak body contains %s) — trusted per docs/spec/94-assembler.md §5", fn.Name, reason)}
		}
		if len(exec.loops) > 0 || len(lowering.loops) > 0 {
			// The span memories and the package cells are the comparison,
			// under the loop coupling.
			return verdictWithCallees(
				verifyLoops(fn, sig, oakBody, exec, lowering, nil, nil, 0),
				exec.summarized,
			)
		}
		if verdict, refuted := trapClaim(); refuted {
			return verdict
		}
		return verdictWithCallees(decideEffects(fn, lowering, exec, nil), exec.summarized)
	}
	// A record result through memory: the run delivered every word
	// (exec.moreResults), the lowering packs every word from one value,
	// and each word is decided in turn under the one execution, one
	// witness pass and one coupling.
	words := 1
	if exec.resultArea != nil && exec.resultChunks > 1 {
		words = exec.resultChunks
	}
	oakTerms, width, reason, ok := lowering.resultTerms(fn, sig, oakBody, words)
	if !ok {
		return Verdict{Kind: VerdictTrusted, Message: fmt.Sprintf("asm unit %s: not verified (the Oak body contains %s) — trusted per docs/spec/94-assembler.md §5", fn.Name, reason)}
	}
	asmTerms := []*term{maskResult(fn, sig, asmTerm, chunk)}
	if words > 1 {
		if len(exec.moreResults) != words-1 {
			return Verdict{Kind: VerdictTrusted, Message: fmt.Sprintf("asm unit %s: not verified (the run delivered %d of the result's %d words) — trusted per docs/spec/94-assembler.md §5", fn.Name, len(exec.moreResults)+1, words)}
		}
		for k, more := range exec.moreResults {
			asmTerms = append(asmTerms, maskResult(fn, sig, more, k+1))
		}
	}
	if !expandCalls && !theoremHasGeneralApplication(nil, asmTerms) && theoremHasGeneralApplication(nil, oakTerms) {
		// The backend may inline a call which the source lowering abstracts.
		// Rebuild the source from its body to recover that equality; retain
		// compact applications when both sides still use call summaries.
		return verifyExecutionWithApplications(fn, sig, oakBody, chunk, asmTerm, exec, reason, ok, true)
	}
	if name := typeText(sig.ReturnType); name == "f32" || name == "f64" {
		// A float result is decided up to its NaN payload (floatCanonicalNaN).
		asmTerms[0] = floatCanonicalNaN(truncate(asmTerms[0], width), width)
		oakTerms[0] = floatCanonicalNaN(truncate(oakTerms[0], width), width)
	}
	if len(exec.loops) > 0 || len(lowering.loops) > 0 {
		verdict := verifyLoops(fn, sig, oakBody, exec, lowering, asmTerms, oakTerms, width)
		verdict.Callees = exec.summarized
		return verdict
	}
	if verdict, refuted := trapClaim(); refuted {
		return verdict
	}
	note := ""
	if len(exec.summarized) > 0 {
		note = " (callees taken at their Oak bodies: " + strings.Join(exec.summarized, ", ") + ")"
	}
	verdict := decideEqual(fn, lowering, asmTerms[0], oakTerms[0], width, note)
	verdict.Callees = exec.summarized
	if verdict.Kind != VerdictProven {
		return verdict
	}
	for k := 1; k < words; k++ {
		if other := decideEqual(fn, lowering, asmTerms[k], oakTerms[k], width, note); other.Kind != VerdictProven {
			other.Callees = exec.summarized
			return other
		}
	}
	effects := decideEffects(fn, lowering, exec, &verdict)
	effects.Callees = exec.summarized
	return effects
}

// decideCells decides, for every package-global cell either side writes,
// that the two sides leave the same value in it (a side that never writes
// a cell leaves its entry value); result is the result's proven verdict
// when the function has one. The proof's message names the cells.
func decideCells(fn *Function, lowering *oakLowering, exec *pathExecutor, result *Verdict) Verdict {
	oakCells := lowering.writtenCells()
	names := map[string]bool{}
	for name := range exec.cells {
		names[name] = true
	}
	for name := range oakCells {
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
		global := exec.globals[name]
		asmCell, oakCell := exec.cells[name], oakCells[name]
		if asmCell == nil {
			asmCell = cellEntry(name, global)
		}
		if oakCell == nil {
			oakCell = cellEntry(name, global)
		}
		verdict := decideEqual(fn, lowering, asmCell, oakCell, cellWidth(global), "")
		if verdict.Kind != VerdictProven {
			verdict.Message = strings.Replace(verdict.Message, "asm unit "+fn.Name, fmt.Sprintf("asm unit %s (the package global %s)", fn.Name, name), 1)
			return verdict
		}
	}
	cells := "the package state it writes (" + strings.Join(sorted, ", ") + ")"
	if result != nil {
		return Verdict{Kind: VerdictProven, Message: result.Message + " and " + cells}
	}
	return Verdict{Kind: VerdictProven, Message: fmt.Sprintf("asm unit %s: proven equal to its Oak body in %s", fn.Name, cells)}
}

// prepareLowering builds the Oak side for a function: the signature's
// contract, the program's declarations, the record and union parameters as
// aggregates, and (in a witness run) the concrete inputs.
func prepareLowering(fn *Function, sig *ast.FunctionStatement, concrete map[string]uint64) *oakLowering {
	lowering := newLowering(sig)
	lowering.arch = fn.Arch
	lowering.records, lowering.adts = fn.Records, fn.ADTs
	lowering.unitConstructions = true
	lowering.checkedTypes = fn.CheckedTypes
	lowering.constants = fn.Constants
	lowering.globals = fn.Globals
	lowering.bindRecordSpans(fn, sig)
	lowering.functions = fn.Callees // the Oak body's calls inline (inlineCall)
	lowering.externs = fn.Externs
	lowering.declareTables(fn.Tables)
	lowering.declareGlobalArrays(fn.Globals)
	lowering.concrete = concrete
	lowering.systemEffects = true
	lowering.returnSlot = fn.ResultSlot
	for _, obj := range fn.FrameObjects {
		if local := frameSpanLocal(obj.Name); local != "" && obj.Elem > 0 && obj.Size/obj.Elem >= spanArrayFieldElements {
			if lowering.spanFieldLocals == nil {
				lowering.spanFieldLocals = map[string]bool{}
			}
			lowering.spanFieldLocals[local] = true
		}
	}
	lowering.bindAggregateParams(sig)
	lowering.declareCells()
	return lowering
}

// bindRecordSpans registers the span-of-record parameters (the executor
// binds the same shape) and takes them out of the scalar parameters
// newLowering guessed them into.
func (lo *oakLowering) bindRecordSpans(fn *Function, sig *ast.FunctionStatement) {
	lo.bindRecordSpansWith(fn.Composites, sig)
}

func (lo *oakLowering) bindRecordSpansWith(comps map[string]Composite, sig *ast.FunctionStatement) {
	for _, param := range sig.Parameters {
		if param == nil || param.Name == nil {
			continue
		}
		arg, _, isRecordSpan, ok := recordSpanOf(comps, param.Type)
		if !isRecordSpan || !ok {
			continue
		}
		if lo.recordSpans == nil {
			lo.recordSpans = map[string]recordSpanArg{}
		}
		lo.recordSpans[param.Name.Value] = arg
		delete(lo.params, param.Name.Value)
		delete(lo.signed, param.Name.Value)
		if isWritableSpan(param.Type) {
			if lo.writableSpans == nil {
				lo.writableSpans = map[string]bool{}
			}
			lo.writableSpans[param.Name.Value] = true
		}
	}
}

// recordSpanPlace is a leaf of a record span's element named by an
// expression — `v[i].f…` (memory `v.f`, index i) or `v[i].f…[j]` (memory
// `v.f`, index i·N + j): the memory, the index, the leaf's name inside the
// element (for a constant-index parameter) and width; handled reports the
// shape matched.
type recordSpanPlace struct {
	span, memory, leafName string
	index                  *term
	width                  int
}

// recordSpanPathOf walks `v[i].f…[j].g…` outside in: each level is a
// field (`.f`) or an array index (`[j]`), down to the span's own
// `root[i]`. The field names build the leaf path and the one array index
// is the element's, so `v[i].a[j]` and `v[i].a[j].f` both resolve — the
// second to the leaf `.a.f`, the field across every element
// (recordSpanArrayElement). An array of arrays is refused: the leaves do
// not name it. The returned expression is the span's own index level.
func recordSpanPathOf(e *ast.IndexExpression) (root *ast.Identifier, path string, arrayIndex ast.Expression, at *ast.IndexExpression, ok bool) {
	cur := e
	for {
		if cur.Dot {
			field, isName := cur.Index.(*ast.Identifier)
			if !isName {
				return nil, "", nil, nil, false
			}
			path = "." + field.Value + path
		} else {
			if _, isRoot := cur.Left.(*ast.Identifier); isRoot {
				break // the span's own index
			}
			if arrayIndex != nil {
				return nil, "", nil, nil, false
			}
			arrayIndex = cur.Index
		}
		next, isIndex := cur.Left.(*ast.IndexExpression)
		if !isIndex {
			return nil, "", nil, nil, false
		}
		cur = next
	}
	if cur.Dot {
		return nil, "", nil, nil, false
	}
	root, isIdent := cur.Left.(*ast.Identifier)
	if !isIdent {
		return nil, "", nil, nil, false
	}
	return root, path, arrayIndex, cur, true
}

// recordSpanLeafContract is the width and signedness of the leaf a
// record-span access names, without lowering anything: operandContract
// asks before the body is lowered, and recordSpanPlaceOf lowers the index
// and records the out-of-range trap, which asking twice would record
// twice.
func (lo *oakLowering) recordSpanLeafContract(e *ast.IndexExpression) (width int, signed, ok bool) {
	if len(lo.recordSpans) == 0 {
		return 0, false, false
	}
	root, path, arrayIndex, _, okPath := recordSpanPathOf(e)
	if !okPath {
		return 0, false, false
	}
	arg, isRecord := lo.recordSpans[root.Value]
	if !isRecord {
		return 0, false, false
	}
	if _, isLocal := lo.locals[root.Value]; isLocal {
		return 0, false, false
	}
	if arrayIndex != nil {
		field, found := arg.arrayNamed(path)
		if !found {
			return 0, false, false
		}
		return field.first.width, field.first.signed, true
	}
	leaf, found := arg.leafNamed(path)
	if !found {
		return 0, false, false
	}
	return leaf.width, leaf.signed, true
}

func (lo *oakLowering) recordSpanPlaceOf(e *ast.IndexExpression) (place recordSpanPlace, handled bool, reason string, ok bool) {
	if len(lo.recordSpans) == 0 {
		return recordSpanPlace{}, false, "", false
	}
	root, path, arrayIndex, cur, okPath := recordSpanPathOf(e)
	if !okPath {
		return recordSpanPlace{}, false, "", false
	}
	arg, isRecord := lo.recordSpans[root.Value]
	if !isRecord {
		return recordSpanPlace{}, false, "", false
	}
	if _, isLocal := lo.locals[root.Value]; isLocal {
		return recordSpanPlace{}, false, "", false
	}
	idx, reason, okIdx := lo.elementIndex(cur.Index)
	if !okIdx {
		return recordSpanPlace{}, true, reason, false
	}
	span := lo.spanRoot(root.Value)
	if lo.concrete != nil || lo.trapDomainTracked {
		// Past the span's length: Oak traps on this input (noted by the
		// witness run under the path).
		lo.addTrap(cmpTerm("hs", idx, lo.spanLenTerm(root.Value, 32)))
		if lo.witnessTrapped {
			return recordSpanPlace{}, true, fmt.Sprintf("an index past len(%s) on this input", root.Value), false
		}
	}
	if arrayIndex != nil {
		j, reason, okJ := lo.elementIndex(arrayIndex)
		if !okJ {
			return recordSpanPlace{}, true, reason, false
		}
		field, found := arg.arrayNamed(path)
		if !found {
			return recordSpanPlace{}, true, fmt.Sprintf("%s is not an array field of %s's element", path, root.Value), false
		}
		length, elemLeaf := field.length, field.first
		if lo.concrete != nil || lo.trapDomainTracked {
			// The array field has its own bound, distinct from the
			// enclosing record span's length and the flattened index.
			lo.addTrap(cmpTerm("hs", j, constTerm(uint64(length), 32)))
			if lo.witnessTrapped {
				return recordSpanPlace{}, true, fmt.Sprintf("an index past the %d elements of %s on this input", length, path), false
			}
		}
		if j.kind == termConst && int64(j.value) >= length {
			return recordSpanPlace{}, true, fmt.Sprintf("an index past the %d elements of %s", length, path), false
		}
		linear := binaryTerm("add", binaryTerm("mul", idx, constTerm(uint64(length), 32)), j)
		return recordSpanPlace{span: span, memory: span + path, leafName: path, index: linear, width: elemLeaf.width}, true, "", true
	}
	if leaf, found := arg.leafNamed(path); found {
		return recordSpanPlace{span: span, memory: span + path, leafName: path, index: idx, width: leaf.width}, true, "", true
	}
	return recordSpanPlace{}, true, fmt.Sprintf("%s is not a scalar leaf of %s's element", path, root.Value), false
}

// assignRecordSpanField lowers `v[i].f… = value` (or `v[i].f…[j] = value`)
// over a span parameter of records as a write to the leaf memory's log
// under the path condition — the writer's counterpart of recordSpanField.
func (lo *oakLowering) assignRecordSpanField(s *ast.IndexAssignmentStatement) (handled bool, reason string, ok bool) {
	if s.Target == nil {
		return false, "", false
	}
	// A whole element assigned, rather than one of its fields.
	if handled, reason, ok := lo.assignRecordSpanElement(s); handled {
		return true, reason, ok
	}
	place, handled, reason, okPlace := lo.recordSpanPlaceOf(s.Target)
	if !handled {
		return false, "", false
	}
	if !okPlace {
		return true, reason, false
	}
	if !lo.writableSpans[place.span] {
		return true, fmt.Sprintf("a store through the view %s", place.span), false
	}
	value, reason, okValue := lo.lower(s.Value, place.width)
	if !okValue {
		return true, reason, false
	}
	lo.writes = appendWrite(lo.writes, place.memory, place.index, truncate(value, place.width), lo.path)
	return true, "", true
}

// recordSpanField lowers `v[i].f…` (a scalar leaf) or `v[i].f…[j]` (an
// element of an array field) over a span parameter of records to the
// leaf's memory at the index — the newest write on the path, else the
// entry select term; handled reports the shape matched.
func (lo *oakLowering) recordSpanField(e *ast.IndexExpression) (t *term, width int, handled bool, reason string, ok bool) {
	place, handled, reason, okPlace := lo.recordSpanPlaceOf(e)
	if !handled || !okPlace {
		return nil, 0, handled, reason, false
	}
	entry := recordFieldTerm(place.span, place.index, place.leafName, place.width, lo.concrete)
	return lo.noteRead(place.memory, len(lo.writes[place.memory]), place.index, lo.spanReader.memoryAt(lo.writes[place.memory], place.index, entry)), place.width, true, "", true
}

// memoryContract is the element contract of a memory a body stores
// through: a span parameter's own, or — a span of records' leaf memory
// (`s.pages`) — the leaf's width (docs/spec/94-assembler.md §9).
func (lo *oakLowering) memoryContract(memory string) (spanContract, bool) {
	if contract, isSpan := lo.spans[memory]; isSpan {
		return contract, true
	}
	if width, isLeaf := lo.recordLeafWidth(memory); isLeaf {
		return spanContract{elemWidth: width}, true
	}
	return spanContract{}, false
}

// recordLeafWidth is the width of a record span's leaf named by a
// parameter `v[k].f` (elementParam folds it to the memory `v.f`).
func (lo *oakLowering) recordLeafWidth(memory string) (int, bool) {
	dot := strings.IndexByte(memory, '.')
	if dot <= 0 {
		return 0, false
	}
	span := lo.spanRoot(memory[:dot])
	arg, _, isRecord := lo.recordSpanAtRoot(span)
	if !isRecord {
		return 0, false
	}
	// A scalar leaf's own memory (`v.f`), or an array field's (`v.a`); the
	// parameter `v[k].a[j]` folds to the memory `v.a[j]`, an element leaf.
	if width, isMemory := arg.memoryWidth(memory[dot:]); isMemory {
		return width, true
	}
	if leaf, isLeaf := arg.leafNamed(memory[dot:]); isLeaf {
		return leaf.width, true
	}
	return 0, false
}

// spanMemoryWidth is the element width of a scalar span memory or one of a
// record span's per-leaf memories. Proof code uses this single lookup so both
// kinds receive the same final-memory and loop-coupling checks.
func (lo *oakLowering) spanMemoryWidth(memory string) (int, bool) {
	if width, isLeaf := lo.recordLeafWidth(memory); isLeaf {
		return width, true
	}
	if width, isLocal := lo.localSpanWidths[memory]; isLocal {
		return width, true // a large owned array of the body or an inlined callee
	}
	contract, isSpan := lo.spans[memory]
	return contract.elemWidth, isSpan
}

// declareCells gives every global the body addresses a local at its entry
// value (a parameter of the same name shadows it, as in the body).
func (lo *oakLowering) declareCells() {
	if len(lo.globals) == 0 {
		return
	}
	if lo.locals == nil {
		lo.locals = map[string]*oakLocal{}
	}
	lo.cells = map[string]*oakLocal{}
	for name, global := range lo.globals {
		if _, isParam := lo.params[name]; isParam {
			continue
		}
		if _, isSpan := lo.spans[name]; isSpan {
			continue
		}
		cell := &oakLocal{value: cellEntry(name, global), width: cellWidth(global)}
		lo.locals[name] = cell
		lo.cells[name] = cell
	}
}

// writtenCells are the cells whose final value is not their entry value:
// the package state the body writes.
func (lo *oakLowering) writtenCells() map[string]*term {
	out := map[string]*term{}
	for name, cell := range lo.cells {
		entry := cellEntry(name, lo.globals[name])
		if cell.value != nil && !(cell.value.kind == termParam && cell.value.name == entry.name) {
			out[name] = cell.value
		}
	}
	return out
}

// lowerUnitBody lowers the statements of a body with no result: the
// package state it writes is what the verdict compares.
func (lo *oakLowering) lowerUnitBody(body ast.Expression) (string, bool) {
	defer lo.enterPrimitiveScope()()

	block, isBlock := body.(*ast.BlockExpression)
	if !isBlock || block.Block == nil {
		return "a unit body that is not a block", false
	}
	if lo.locals == nil {
		lo.locals = map[string]*oakLocal{}
	}
	lo.unitDepth++
	defer func() { lo.unitDepth-- }()
	for index, stmt := range block.Block.Statements {
		if lo.sysEnded {
			return "a statement after an exception return", false
		}
		switch s := stmt.(type) {
		case *ast.ExpressionStatement:
			if match, isMatch := s.Expression.(*ast.MatchExpression); isMatch {
				if reason, ok := lo.lowerConditionalStatement(match); !ok {
					return reason, false
				}
				continue
			}
			if handled, reason, ok := lo.lowerSystemEffect(s.Expression, index == len(block.Block.Statements)-1); handled {
				// An instruction function with an effect: one event of the
				// body, in order (asm/system_effects.go).
				if !ok {
					return reason, false
				}
				continue
			}
			if reason, isAssert, ok := lo.lowerAssert(s.Expression); isAssert {
				if !ok {
					return reason, false
				}
				continue
			}
			if handled, reason, ok := lo.lowerUnitCall(s.Expression); handled {
				if !ok {
					return reason, false
				}
				continue
			}
			return "an expression statement for its effect", false
		case *ast.VariableDeclaration:
			if reason, ok := lo.declareLocal(s); !ok {
				return reason, false
			}
		case *ast.AssignmentStatement:
			if reason, ok := lo.assignLocal(s); !ok {
				return reason, false
			}
		case *ast.IndexAssignmentStatement:
			if reason, ok := lo.assignIndexed(s); !ok {
				return reason, false
			}
		case *ast.WhileStatement:
			if reason, ok := lo.lowerWhile(s); !ok {
				return reason, false
			}
		default:
			return fmt.Sprintf("%T", stmt), false
		}
	}
	return "", true
}

// resultComposite is the function's record or union result when the
// executor binds it (one register chunk), with its leaves.
func resultComposite(fn *Function, sig *ast.FunctionStatement) ([]compositeLeaf, int, bool) {
	name := typeText(sig.ReturnType)
	comp, isComposite := fn.Composites[name]
	if !isComposite || len(comp.Fields) == 0 {
		return nil, 0, false
	}
	leaves, _, ok := compositeLeaves(fn.Composites, name, "", 0, nil)
	return leaves, int((comp.Size + 7) / 8), ok
}

// resultTerm lowers the Oak body to the term the executor's result is
// compared with: a scalar at the contract width, or a record's register
// chunk (lo.resultChunk: the first for a one-chunk record) packed from
// its leaves (width 64).
func (lo *oakLowering) resultTerm(fn *Function, sig *ast.FunctionStatement, oakBody ast.Expression) (*term, int, string, bool) {
	if leaves, _, isComposite := resultComposite(fn, sig); isComposite {
		typ, ok := lo.oakTypeOf(sig.ReturnType)
		if !ok || typ.kind == oakScalar {
			return nil, 0, "a result whose type has no model", false
		}
		value, reason, ok := lo.aggregateValue(oakBody, typ)
		if !ok {
			return nil, 0, reason, false
		}
		packed, ok := packAggregateChunk(value, leaves, int64(lo.resultChunk))
		if !ok {
			return nil, 0, "a record result with a leaf the layout lacks", false
		}
		return packed, 64, "", true
	}
	width, _, _ := contractBits(sig.ReturnType)
	t, reason, ok := lo.lower(oakBody, width)
	return t, width, reason, ok
}

// resultTerms lowers the Oak body once and packs every word of a record
// result returned through memory (words of them, executeBodyChunk's
// resultChunks): the executor's one run delivers as many. For a scalar or
// a register-chunk record it is resultTerm's one term.
func (lo *oakLowering) resultTerms(fn *Function, sig *ast.FunctionStatement, oakBody ast.Expression, words int) ([]*term, int, string, bool) {
	leaves, _, isComposite := resultComposite(fn, sig)
	if !isComposite || words <= 1 {
		t, width, reason, ok := lo.resultTerm(fn, sig, oakBody)
		return []*term{t}, width, reason, ok
	}
	typ, ok := lo.oakTypeOf(sig.ReturnType)
	if !ok || typ.kind == oakScalar {
		return nil, 0, "a result whose type has no model", false
	}
	value, reason, ok := lo.aggregateValue(oakBody, typ)
	if !ok {
		return nil, 0, reason, false
	}
	out := make([]*term, words)
	for k := range out {
		packed, ok := packAggregateChunk(value, leaves, int64(k))
		if !ok {
			return nil, 0, "a record result with a leaf the layout lacks", false
		}
		out[k] = packed
	}
	return out, 64, "", true
}

// maskResult hides the padding bytes of a record result's chunk (the Oak
// side never reads them, so the comparison is over the fields alone).
func maskResult(fn *Function, sig *ast.FunctionStatement, asmTerm *term, chunk int) *term {
	leaves, _, isComposite := resultComposite(fn, sig)
	if !isComposite {
		return asmTerm
	}
	return binaryTerm("and", zeroExtend(asmTerm, 64), constTerm(leafMask(leaves, int64(chunk)), 64))
}

// compositeParamLeaves names every leaf of the record and union
// parameters (witness runs assign them like scalars).
func compositeParamLeaves(fn *Function, sig *ast.FunctionStatement) []string {
	var names []string
	for _, param := range sig.Parameters {
		if comp, isComposite := fn.Composites[typeText(param.Type)]; isComposite && len(comp.Fields) > 0 {
			if leaves, _, ok := compositeLeaves(fn.Composites, typeText(param.Type), param.Name.Value, 0, nil); ok {
				for _, leaf := range leaves {
					names = append(names, leaf.name)
				}
			}
		}
	}
	return names
}

// tailRecursionAsLoop rewrites a tail-recursive body `c ? v | f(args)` (or
// `c ? f(args) | v`) into the loop it denotes — the parameters as locals,
// `while <continue> { fresh temporaries for the arguments; parameters =
// temporaries }`, then the value arm — so the verifier's loop machinery
// couples it with the backend's loop. Only scalar parameters qualify.
func tailRecursionAsLoop(sig *ast.FunctionStatement, body ast.Expression) (ast.Expression, bool) {
	if block, isBlock := body.(*ast.BlockExpression); isBlock {
		if block.Block == nil || len(block.Block.Statements) != 1 {
			return nil, false
		}
		es, isExpr := block.Block.Statements[0].(*ast.ExpressionStatement)
		if !isExpr {
			return nil, false
		}
		body = es.Expression
	}
	match, isMatch := body.(*ast.MatchExpression)
	if !isMatch {
		return nil, false
	}
	whenTrue, whenFalse, isBool := boolConditional(match)
	if !isBool {
		return nil, false
	}
	isSelf := func(expr ast.Expression) (*ast.InvocationExpression, bool) {
		call, isCall := expr.(*ast.InvocationExpression)
		if !isCall {
			return nil, false
		}
		ident, isIdent := call.Function.(*ast.Identifier)
		return call, isIdent && sig.Name != nil && ident.Value == sig.Name.Value && len(call.Arguments) == len(sig.Parameters)
	}
	tail, tailIsTrue := isSelf(whenTrue)
	if _, falseIsSelf := isSelf(whenFalse); falseIsSelf == tailIsTrue {
		return nil, false // both arms or neither
	}
	value := whenFalse
	if !tailIsTrue {
		tail, _ = isSelf(whenFalse)
		value = whenTrue
	}
	continueWhile := match.Scrutinee
	if !tailIsTrue {
		negated, ok := negateCondition(match.Scrutinee)
		if !ok {
			return nil, false
		}
		continueWhile = negated
	}
	var statements []ast.Statement
	var updates []ast.Statement
	for i, param := range sig.Parameters {
		if _, _, ok := contractBits(param.Type); !ok {
			return nil, false
		}
		name := param.Name
		// The parameter becomes a local of its own type, initialized from itself.
		statements = append(statements, &ast.VariableDeclaration{Token: name.Token, Name: name, Type: param.Type, Value: &ast.Identifier{Token: name.Token, Value: name.Value}})
		temp := &ast.Identifier{Token: name.Token, Value: name.Value + "#next"}
		updates = append(updates, &ast.VariableDeclaration{Token: name.Token, Name: temp, Type: param.Type, Value: tail.Arguments[i]})
	}
	for _, param := range sig.Parameters {
		name := param.Name
		updates = append(updates, &ast.AssignmentStatement{Token: name.Token, Name: name, Value: &ast.Identifier{Token: name.Token, Value: name.Value + "#next"}})
	}
	statements = append(statements, &ast.WhileStatement{Token: match.Token, Condition: continueWhile, Body: &ast.BlockStatement{Token: match.Token, Statements: updates}})
	statements = append(statements, &ast.ExpressionStatement{Token: match.Token, Expression: value})
	return &ast.BlockExpression{Token: match.Token, Block: &ast.BlockStatement{Token: match.Token, Statements: statements}}, true
}

var negatedComparison = map[string]string{"==": "!=", "!=": "==", "<": ">=", ">=": "<", "<=": ">", ">": "<="}

// negateCondition negates a condition built from comparisons with `&&`
// and `||` (De Morgan), the shapes lowerCondition reads.
func negateCondition(expr ast.Expression) (ast.Expression, bool) {
	infix, isInfix := expr.(*ast.InfixExpression)
	if !isInfix {
		return nil, false
	}
	switch infix.Operator {
	case "&&", "||":
		left, okL := negateCondition(infix.Left)
		right, okR := negateCondition(infix.Right)
		if !okL || !okR {
			return nil, false
		}
		op := "||"
		if infix.Operator == "||" {
			op = "&&"
		}
		return &ast.InfixExpression{Token: infix.Token, Left: left, Operator: op, Right: right}, true
	}
	if negated, ok := negatedComparison[infix.Operator]; ok {
		return &ast.InfixExpression{Token: infix.Token, Left: infix.Left, Operator: negated, Right: infix.Right}, true
	}
	return nil, false
}

// newLowering builds the Oak-side contract from the signature.
func newLowering(sig *ast.FunctionStatement) *oakLowering {
	// locals is created here so every path that declares one — a statement
	// body, or a block or match in result position (resultTerm through
	// aggregateValue) — writes into a map; the dbs pilot's `--native` panic
	// was a nil map on the result path (docs/notes/dbs-feedback-2026-09.md).
	lowering := &oakLowering{params: map[string]int{}, signed: map[string]bool{}, spans: map[string]spanContract{}, fresh: map[string]int{}, floats: map[string]int{}, locals: map[string]*oakLocal{}, writableSpans: map[string]bool{}, rootContracts: map[string]spanContract{}}
	lowering.primitiveScope = sourcePrimitiveScope(sig)
	for _, param := range sig.Parameters {
		if elem, _, isSpan := spanShape(param.Type); isSpan {
			if isWritableSpan(param.Type) {
				lowering.writableSpans[param.Name.Value] = true
				lowering.rootContracts[param.Name.Value] = lowering.spans[param.Name.Value]
			}
			elemType := cellValueType(typeText(param.Type.(*ast.IndexExpression).Left))
			lowering.spans[param.Name.Value] = spanContract{elemWidth: int(elem) * 8, signed: strings.HasPrefix(elemType, "i"), float: elemType == "f32" || elemType == "f64"}
			continue
		}
		bits, signed, _ := contractBits(param.Type)
		lowering.params[param.Name.Value] = bits
		lowering.signed[param.Name.Value] = signed
		if text := typeText(param.Type); text == "f32" || text == "f64" {
			lowering.floats[param.Name.Value] = bits
		}
		if bits < 32 {
			lowering.fresh[upperBitsName(param.Name.Value)] = 32 - bits
		}
	}
	return lowering
}

// contractBits is the width in bits of a scalar contract type (u8 → 8,
// Bool → 1, u32 → 32, ...) and its signedness. The verifier models a
// value at exactly its type's width; the register carrying it is wider.
func contractBits(expr ast.Expression) (bits int, signed bool, ok bool) {
	switch typeText(expr) {
	case "u8", "byte":
		return 8, false, true
	case "i8":
		return 8, true, true
	case "u16":
		return 16, false, true
	case "i16":
		return 16, true, true
	case "u32", "rune":
		return 32, false, true
	case "i32":
		return 32, true, true
	case "u64":
		return 64, false, true
	case "i64":
		return 64, true, true
	case "Bool":
		return 1, false, true
	case "f32":
		// A float is its IEEE bit pattern to the decider (asm/floats_lowering.go).
		return 32, false, true
	case "f64":
		return 64, false, true
	}
	return 0, false, false
}

// AAPCS64 assigns the low word of a scalar or span length. Reading Xn
// before a real Wn write also observes 32 independent bits of padding.
const arm64UpperWordSuffix = "#upper32"

func arm64EntryWord(name string, low *term, widths map[string]int, input func(string, int) *term) *term {
	high := name + arm64UpperWordSuffix
	widths[high] = 32
	return binaryTerm("or", zeroExtend(low, 64), binaryTerm("shl", zeroExtend(input(high, 32), 64), constTerm(32, 64)))
}

// upperBitsName names the unspecified register bits above a narrow
// parameter (`a#hi`): a parameter of the verification like any other.
func upperBitsName(param string) string { return param + "#hi" }

// decideEqual is the equality decision for two lowered terms: witnesses,
// the linear normal form, then the bit level. note is appended to a proof.
// witnessVisitBudget bounds the node visits of decideEqual's witness pass
// (the terms' DAG size times the inputs evaluated).
const witnessVisitBudget = 4000000

// canonical rewrites a term for the decision so that one value has one
// spelling on both sides: a product by a constant power of two is the
// shift the backend's strength reduction emits (`n * 8` against `lsl
// #3`), rebuilt through the constructors so their folds apply. The
// lowering itself keeps the product, which the refinement model renders
// (Oak.LoweringRefinement); only the comparison canonicalizes.
func canonical(t *term) *term {
	return canonicalMemo(t, newCanonicalTable(), map[*term]bool{})
}

// compareSmallConditional distributes an equality test over a narrow
// conditional value. Package status cells and u16 counters are commonly
// updated as a chain of `condition ? update : prior`; testing the final value
// against zero otherwise leaves the whole decision tree inside one comparison.
// The machine CFG has already split those decisions into branches, so spelling
// the source test arm by arm lets the two decision trees meet without one large
// bit diagram.
//
// The rewrite is deliberately limited to at-most-u16 eq/ne tests against a
// constant. It is pointwise: (c ? x : y) == k is c ? (x == k) : (y == k),
// and likewise for !=. Memoizing by arm preserves sharing in the input DAG.
func compareSmallConditional(code string, value, constant *term) (*term, bool) {
	if (code != "eq" && code != "ne") || value == nil || constant == nil || value.kind != termIte || constant.kind != termConst || value.width > 16 || constant.width != value.width {
		return nil, false
	}
	memo := map[*term]*term{}
	var compare func(*term) *term
	compare = func(arm *term) *term {
		if done, seen := memo[arm]; seen {
			return done
		}
		if arm.kind != termIte {
			out := cmpTerm(code, arm, constant)
			memo[arm] = out
			return out
		}
		left, right := compare(arm.left), compare(arm.right)
		var out *term
		cond := truncate(arm.cond, 1)
		asWidth := func(bit *term) *term { return zeroExtend(bit, value.width) }
		switch {
		case equalTerms(left, right):
			out = left
		case left.kind == termConst && right.kind == termConst && left.value == 1 && right.value == 0:
			out = asWidth(cond)
		case left.kind == termConst && right.kind == termConst && left.value == 0 && right.value == 1:
			out = asWidth(notTerm(cond))
		case left.kind == termConst && left.value == 0:
			prior := truncate(right, 1)
			// A fail-closed update is `c = prior && fail; c ? error :
			// prior`. Testing it for the non-error value yields
			// `not (prior && fail) && prior`, i.e. `prior && not fail`.
			// Keep that linear conjunction instead of nesting the whole
			// prior predicate under its own negation again.
			var fail *term
			if cond.kind == termBinary && cond.op == "and" && cond.width == 1 {
				switch {
				case equalTerms(cond.left, prior):
					fail = cond.right
				case equalTerms(cond.right, prior):
					fail = cond.left
				}
			}
			if fail != nil {
				out = asWidth(binaryTerm("and", prior, notTerm(fail)))
			} else {
				out = asWidth(binaryTerm("and", notTerm(cond), prior))
			}
		case left.kind == termConst && left.value == 1:
			out = asWidth(binaryTerm("or", cond, truncate(right, 1)))
		case right.kind == termConst && right.value == 0:
			out = asWidth(binaryTerm("and", cond, truncate(left, 1)))
		case right.kind == termConst && right.value == 1:
			out = asWidth(binaryTerm("or", notTerm(cond), truncate(left, 1)))
		default:
			out = iteTerm(arm.cond, left, right)
		}
		memo[arm] = out
		return out
	}
	return compare(value), true
}

// A canonicalTable is canonicalMemo's memo: the canonical form of each
// term it has seen, and each term's one-bit truncation, built once so the
// truncation is the same node every time and its canonical form is found
// in done rather than recomputed through the term's shared subgraph.
type canonicalTable struct {
	done  map[*term]*term
	bit   map[*term]*term
	masks map[canonicalMask]map[*term]*term
	// run is the verification the table's rules are recorded in, found
	// the first time one fires (asm/rules.go): a table is made and used
	// within one verification, on its goroutine.
	run      *ruleRun
	runFound bool
}

type canonicalMask struct {
	value                              uint64
	inputWidth, maskWidth, resultWidth int
}

func newCanonicalTable() *canonicalTable {
	return &canonicalTable{done: map[*term]*term{}, bit: map[*term]*term{}}
}

// bitOf is truncate(t, 1), one node per t.
func (m *canonicalTable) bitOf(t *term) *term {
	if b, seen := m.bit[t]; seen {
		return b
	}
	b := truncate(t, 1)
	m.bit[t] = b
	return b
}

// maskConditional distributes a low mask over shared conditional arms. A
// single table serves the whole normalization, including separately allocated
// masks with the same value and widths. Applying that mask twice is idempotent.
func (m *canonicalTable) maskConditional(value, maskTerm *term, resultWidth int) *term {
	key := canonicalMask{value: maskTerm.value, inputWidth: value.width, maskWidth: maskTerm.width, resultWidth: resultWidth}
	if m.masks == nil {
		m.masks = make(map[canonicalMask]map[*term]*term)
	}
	arms := m.masks[key]
	if arms == nil {
		arms = make(map[*term]*term)
		m.masks[key] = arms
	}
	var visit func(*term) *term
	visit = func(x *term) *term {
		if masked, ok := arms[x]; ok {
			return masked
		}
		var masked *term
		switch {
		case x.kind == termIte:
			left, right := visit(x.left), visit(x.right)
			if x.width == resultWidth && left == x.left && right == x.right {
				masked = x
			} else {
				masked = iteTerm(x.cond, left, right)
			}
		case maskTerm.value == mask(value.width) && value.width < resultWidth:
			masked = zeroExtend(adaptWidth(x, value.width), resultWidth)
		case maskTerm.value == mask(resultWidth):
			masked = adaptWidth(x, resultWidth)
		default:
			masked = adaptWidth(binaryTerm("and", adaptWidth(x, resultWidth), maskTerm), resultWidth)
		}
		arms[x] = masked
		arms[masked] = masked
		return masked
	}
	return visit(value)
}

func canonicalMemo(t *term, memo *canonicalTable, boolean map[*term]bool) *term {
	if t == nil {
		return nil
	}
	if done, seen := memo.done[t]; seen {
		return done
	}
	var out *term
	switch t.kind {
	case termConst, termParam:
		out = t
	case termFloat, termQuant:
		out = t // an operation's spelling is its identity; a binder's body stays as built
	case termApply:
		args, changed := rewriteTermArgs(t.args, func(arg *term) *term { return canonicalMemo(arg, memo, boolean) })
		if changed {
			out = applyTerm(t.name, t.width, args...)
		} else {
			out = t
		}
	default:
		left, right, cond := canonicalMemo(t.left, memo, boolean), canonicalMemo(t.right, memo, boolean), canonicalMemo(t.cond, memo, boolean)
		switch t.kind {
		case termBinary:
			out = canonicalBitwiseIn(memo, t, left, right)
			if out == nil && t.op == "mul" && left.width == t.width {
				switch {
				case right.kind == termConst && right.value != 0 && right.value&(right.value-1) == 0:
					out = binaryTerm("shl", left, constTerm(uint64(bits.TrailingZeros64(right.value)), t.width))
				case left.kind == termConst && left.value != 0 && left.value&(left.value-1) == 0 && right.width == t.width:
					out = binaryTerm("shl", right, constTerm(uint64(bits.TrailingZeros64(left.value)), t.width))
				}
			}
			if out == nil && t.op == "and" && right.kind == termConst && isLowMask(right.value) {
				switch {
				case left.kind == termIte:
					out = memo.maskConditional(left, right, t.width)
				case right.value == mask(t.width) && left.width > t.width:
					// A full mask at the term's width over a wider operand is
					// its truncation, which folds a zero-extension away; a
					// truncation that only wraps the operand again is left.
					if tr := truncate(left, t.width); !(tr.kind == termBinary && tr.op == "and" && tr.left == left) {
						out = canonicalMemo(tr, memo, boolean)
					}
				}
			}
			if out == nil && (t.op == "and" || t.op == "or") && left.width == right.width && right.width == t.width {
				// Boolean algebra the machine's branches leave behind: a
				// path condition and its complement, joined where the two
				// paths merge, are a tautology (`here != n or here == n`)
				// or a contradiction; a conjunct with zero is zero, a
				// disjunct with every bit set is every bit.
				switch {
				case t.op == "and" && ((left.kind == termConst && left.value == 0) || (right.kind == termConst && right.value == 0)):
					out = constTerm(0, t.width)
				case t.op == "or" && ((left.kind == termConst && left.value == mask(t.width)) || (right.kind == termConst && right.value == mask(t.width))):
					out = constTerm(mask(t.width), t.width)
				case t.width == 1 && complementary(left, right):
					if t.op == "or" {
						out = constTerm(1, 1)
					} else {
						out = constTerm(0, 1)
					}
				}
			}
			if out == nil && t.op == "and" && t.width == 1 && right.kind == termConst && right.value == 1 && left.width > 1 && left.kind == termBinary && (left.op == "and" || left.op == "or" || left.op == "xor") && booleanValued(left, boolean) {
				// A 1/0 value's low bit is the value: the truncation of a
				// bitwise combination of 1/0 values to one bit is the
				// combination of their truncations (`eor w, w, #1` then
				// the bit: the negation of the bit), so the machine's
				// negations and the Oak body's meet at one width.
				out = canonicalMemo(binaryTerm(left.op, memo.bitOf(left.left), memo.bitOf(left.right)), memo, boolean)
			}
			if out == nil && t.op == "xor" && t.width == 1 && right.kind == termConst && right.value == 1 && left.kind == termBinary && left.op == "xor" && left.width == 1 && left.right.kind == termConst && left.right.value == 1 {
				out = left.left // a double negation
			}
			if out == nil && t.op == "xor" && t.width == 1 {
				// The negation of a comparison is the opposite comparison:
				// `here < found` as the Oak body writes it, against the
				// machine's `not (here >= found)` from a branch taken the
				// other way, spell one term.
				switch {
				case left.kind == termCmp && left.width == 1 && right.kind == termConst && right.value == 1:
					out = negatedCmp(left)
				case right.kind == termCmp && right.width == 1 && left.kind == termConst && left.value == 1:
					out = negatedCmp(right)
				}
			}
			if out == nil && left.width == right.width {
				// One operand order for a product or a sum with a constant
				// — the constant first in a product (`96 * g`, as the Oak
				// body writes it, against the machine's `g * 96`), last in
				// a sum (`x + 1`); an or or xor with zero is its operand (a
				// fold from zero starts `0 | x`), an and with a full mask
				// too. The two sides then spell one term where they meant
				// one, and meet in equalTerms rather than in a diagram.
				switch {
				case t.op == "mul" && right.kind == termConst && left.kind != termConst:
					out = adaptWidth(binaryTerm("mul", right, left), t.width)
				case t.op == "add" && left.kind == termConst && right.kind != termConst:
					out = adaptWidth(binaryTerm("add", right, left), t.width)
				case (t.op == "or" || t.op == "xor") && left.kind == termConst && left.value == 0 && right.width == t.width:
					out = right
				case (t.op == "or" || t.op == "xor") && right.kind == termConst && right.value == 0 && left.width == t.width:
					out = left
				case t.op == "and" && right.kind == termConst && right.value == mask(t.width) && left.width == t.width:
					out = left
				case t.op == "and" && left.kind == termConst && left.value == mask(t.width) && right.width == t.width:
					out = right
				}
			}
			if out == nil {
				if left == t.left && right == t.right {
					out = t
				} else {
					out = binaryTerm(t.op, left, right)
					out = adaptWidth(out, t.width)
				}
			}
		case termCmp:
			if narrow := narrowComparison(t, left, right); narrow != nil {
				// An unsigned comparison of zero-extended values at a wide
				// width is the comparison at their own (`cmp x1, x0` over
				// two u32 parameters, against the Oak body's `start > n`).
				left, right = narrow.left, narrow.right
			}
			if value, ok := unsignedZeroComparison(t.op, left, right); ok {
				// The literal zero may only appear after canonicalizing its
				// operand (`x & 0`, a pruned conditional), so repeat the
				// constructor's unsigned-order fold here before reading the
				// other, potentially very large operand.
				out = constTerm(value, t.width)
			} else {
				if distributed, ok := compareSmallConditional(t.op, left, right); ok {
					out = canonicalMemo(adaptWidth(distributed, t.width), memo, boolean)
				} else if distributed, ok := compareSmallConditional(t.op, right, left); ok {
					// Equality and inequality are symmetric; keep the conditional
					// in the position the helper expects.
					out = canonicalMemo(adaptWidth(distributed, t.width), memo, boolean)
				}
			}
			if out != nil {
				break
			}
			switch {
			case right.kind == termConst && right.value > 1 && (t.op == "eq" || t.op == "ne") && booleanValued(left, boolean):
				value := uint64(0)
				if t.op == "ne" {
					value = 1
				}
				out = constTerm(value, t.width)
			case left.kind == termConst && left.value > 1 && (t.op == "eq" || t.op == "ne") && booleanValued(right, boolean):
				value := uint64(0)
				if t.op == "ne" {
					value = 1
				}
				out = constTerm(value, t.width)
			case right.kind == termConst && right.value == 1 && (t.op == "eq" || t.op == "ne") && booleanValued(left, boolean):
				// A value already known to be 0/1 compares with one as
				// itself, or its negation. This commonly follows a cset-like
				// status test through another comparison at register width.
				out = left
				if t.op == "ne" {
					out = notTerm(left)
				}
				out = adaptWidth(out, t.width)
			case left.kind == termConst && left.value == 1 && (t.op == "eq" || t.op == "ne") && booleanValued(right, boolean):
				out = right
				if t.op == "ne" {
					out = notTerm(right)
				}
				out = adaptWidth(out, t.width)
			case right.kind == termConst && right.value == 0 && (t.op == "eq" || t.op == "ne") && left.kind == termBinary && left.op == "and" && left.right.kind == termConst && left.right.value == mask(left.width) && left.left.width > left.width && significantBits(left.left) <= 1:
				// A known 0/1 value tests as its low bit even when a narrow
				// register view wrapped it in a wider full mask. Read only
				// that bit; re-entering on this small Boolean expression
				// avoids rebuilding the value's surrounding decision DAG.
				bit := canonicalMemo(truncate(left.left, 1), memo, boolean)
				if t.op == "eq" {
					bit = notTerm(bit)
				}
				out = canonicalMemo(adaptWidth(bit, t.width), memo, boolean)
			case right.kind == termConst && right.value == 0 && t.op == "ne" && booleanValued(left, boolean):
				// A zero test of a 1/0 value is the value (the machine's
				// `cset` then `cmp #0`); of its negation, the negation.
				out = adaptWidth(left, t.width)
			case right.kind == termConst && right.value == 0 && t.op == "eq" && booleanValued(left, boolean):
				out = adaptWidth(binaryTerm("xor", left, constTerm(1, left.width)), t.width)
			case left.width == right.width && selfComparison[t.op] != 0 && func() bool { budget := sameTermBudget; return sameTerm(left, right, &budget) }():
				// A term compared with itself: a write log's read at the
				// index of its own last write (`ew[i] = v` then `ew[i]`)
				// asks `i = i` before yielding v, and the reads it would
				// otherwise fall through to are dead.
				out = constTerm(uint64(selfComparison[t.op]-1), t.width)
			case left == t.left && right == t.right:
				out = t
			default:
				out = &term{kind: termCmp, width: t.width, op: t.op, left: left, right: right}
			}
		case termIte:
			if cond.kind == termCmp && cond.width != 1 {
				// A conditional's comparison at one bit: the Oak body's
				// `start > n ? n : start` and the machine's `csel` meet
				// whatever width each compared at.
				cond = truncate(cond, 1)
			}
			budget := sameTermBudget
			if left.kind == termConst && right.kind == termConst && left.value == 1 && right.value == 0 && booleanValued(cond, boolean) {
				// `c ? 1 : 0` (the machine's cset) of a 1/0 condition is
				// the condition, at the conditional's width; `c ? 0 : 1`
				// its negation. The Oak side's `any` (an or of lane
				// tests) and the machine's (a reduction, cset, cmp) then
				// meet as one shape.
				out = adaptWidth(cond, t.width)
			} else if left.kind == termConst && right.kind == termConst && left.value == 0 && right.value == 1 && booleanValued(cond, boolean) {
				out = adaptWidth(binaryTerm("xor", cond, constTerm(1, cond.width)), t.width)
			} else if left.width == right.width && sameTerm(left, right, &budget) {
				// A conditional with one value on both arms is that value:
				// the join of two paths that agree.
				out = adaptWidth(left, t.width)
			} else if left == t.left && right == t.right && cond == t.cond {
				out = t
			} else {
				out = iteTerm(cond, left, right)
				out = adaptWidth(out, t.width)
			}
		case termSelect:
			if left == t.left {
				out = t
			} else {
				out = selectTerm(t.name, left, t.width)
			}
		default:
			out = t
		}
	}
	memo.done[t] = out
	return out
}

// canonicalIteCond normalizes a conditional's condition to a canonical
// polarity so that `ite(c, a, b)` and `ite(!c, b, a)` — e.g. machine `b.ls`
// against Oak `>` (`hi`), or a 1-bit `xor(c, 1)` — spell one term. Every
// flipped pair in negatedCondition is an exact Boolean complement under
// conditionFromFlags for all flag kinds ("", "add:", "and:") and widths.
func canonicalIteCond(cond *term) (*term, bool) {
	swapped := false
	for cond != nil && cond.kind == termBinary && cond.op == "xor" && cond.width == 1 {
		if cond.right != nil && cond.right.kind == termConst && cond.right.value == 1 && cond.left != nil && cond.left.width == 1 {
			cond = cond.left
			swapped = !swapped
			continue
		}
		if cond.left != nil && cond.left.kind == termConst && cond.left.value == 1 && cond.right != nil && cond.right.width == 1 {
			cond = cond.right
			swapped = !swapped
			continue
		}
		break
	}
	if cond != nil && cond.kind == termCmp && cond.left != nil && cond.right != nil {
		kind, bare := splitFlagsKind(cond.op)
		canonBare := bare
		flip := false
		switch bare {
		case "cs":
			canonBare = "hs"
		case "cc":
			canonBare = "hs"
			flip = true
		case "ne":
			canonBare = "eq"
			flip = true
		case "lo":
			canonBare = "hs"
			flip = true
		case "ls":
			canonBare = "hi"
			flip = true
		case "lt":
			canonBare = "ge"
			flip = true
		case "le":
			canonBare = "gt"
			flip = true
		case "pl":
			canonBare = "mi"
			flip = true
		case "vc":
			canonBare = "vs"
			flip = true
		}
		if canonBare != bare || cond.width != 1 {
			op := canonBare
			if kind != "" {
				op = kind + ":" + canonBare
			}
			cond = &term{kind: termCmp, width: 1, op: op, left: cond.left, right: cond.right}
			if flip {
				swapped = !swapped
			}
		}
	}
	return cond, swapped
}

// normalizeCmpOp canonicalizes ARM synonym condition codes (`cs` -> `hs`,
// `cc` -> `lo`) while preserving any flag-source prefix (`add:`, `and:`).
func normalizeCmpOp(op string) string {
	kind, bare := splitFlagsKind(op)
	switch bare {
	case "cs":
		bare = "hs"
	case "cc":
		bare = "lo"
	default:
		return op
	}
	if kind != "" {
		return kind + ":" + bare
	}
	return bare
}

func decideEqual(fn *Function, lowering *oakLowering, asmTerm, oakTerm *term, width int, note string) Verdict {
	asmTerm = canonical(truncate(asmTerm, width))
	oakTerm = canonical(adaptWidth(oakTerm, width))
	// The input domain — every union tag one of its variants, the machine
	// not trapping — restricts the equality: it is checked on the
	// witnesses and conjoined at the bit level only once a bit differs,
	// as the reads' consistency is, since equality everywhere is equality
	// inside the domain and most bodies prove without it (wrapping both
	// terms in the domain cost the diagrams a quarter of the proofs).
	domain := lowering.domainCondition()
	abstractCalls := theoremHasGeneralApplication(asmTerm, []*term{oakTerm, domain})

	// The unknowns are every parameter either side mentions: scalars, span
	// lengths, span elements, and span bases — at the width each is
	// declared (a span element's width is its element type's).
	mentioned := map[string]bool{}
	collectParams(asmTerm, mentioned)
	collectParams(oakTerm, mentioned)
	if domain != nil {
		// The domain's own unknowns (a union tag, the operands of the
		// guard the machine traps on) are variables of the decision too;
		// a parameter the blaster does not know would blast to a constant
		// and the domain to false, and every difference with it.
		collectParams(domain, mentioned)
	}
	params := map[string]int{}
	names := make([]string, 0, len(mentioned))
	for name := range mentioned {
		names = append(names, name)
		params[name] = lowering.declaredWidth(name)
	}
	sort.Strings(names)

	// Witnesses first: a disagreement is a definite mismatch regardless of
	// what normalization would say. The terms are numbered once and
	// evaluated through slices (termEvaluator); a memory built by a chain
	// of summarized stores is a large DAG, and the pass is thinned so that
	// it visits a bounded number of nodes — the witnesses are the early
	// refutation, the decision below is the proof.
	evaluator := newTermEvaluator(asmTerm, oakTerm, domain)
	evaluator.quantBudget = witnessQuantifierStepBudget
	inputs := witnessInputs(names, params)
	if abstractCalls {
		// Application values are arbitrary interpretations, not executable
		// call results. They provide neither refutations nor witness evidence.
		inputs = nil
	}
	if visits := len(evaluator.terms) * len(inputs); visits > witnessVisitBudget {
		stride := (visits + witnessVisitBudget - 1) / witnessVisitBudget
		thinned := inputs[:0:0]
		for i := 0; i < len(inputs); i += stride {
			thinned = append(thinned, inputs[i])
		}
		inputs = thinned
	}
	checked := false
	for _, env := range inputs {
		if !lowering.inDomain(env) {
			continue
		}
		evaluator.begin()
		if domain != nil {
			dom := evaluator.eval(domain, env)
			if evaluator.quantAborted {
				break
			}
			if dom&1 == 0 {
				continue
			}
		}
		got := evaluator.eval(asmTerm, env)
		want := evaluator.eval(oakTerm, env)
		if evaluator.quantAborted {
			break
		}
		checked = true
		if got != want {
			return Verdict{Kind: VerdictMismatch, Message: fmt.Sprintf("asm unit %s disagrees with its Oak body at %s: asm yields %d, Oak yields %d (asm term %s; Oak term %s)", fn.Name, describeEnv(names, env), got, want, asmTerm, oakTerm), counterexample: env}
		}
	}
	if a, o := asmTerm.linearAt(width), oakTerm.linearAt(width); a != nil && o != nil && a.equal(o) {
		return Verdict{Kind: VerdictProven, Message: fmt.Sprintf("asm unit %s: proven equal to its Oak body (linear normal form %s)%s", fn.Name, a, note)}
	} else if os.Getenv("OAK_VERIFY_TRACE") != "" {
		fmt.Fprintf(os.Stderr, "verify %s: not one linear form\n  asm: %s -> %v\n  oak: %s -> %v\n", fn.Name, asmTerm, a, oakTerm, o)
	}
	if equalTerms(asmTerm, adaptWidth(oakTerm, width)) {
		// The same term on both sides (a memory both sides built from the
		// same stores, a call summary's result): no diagram needed.
		if os.Getenv("OAK_VERIFY_TRACE") != "" {
			fmt.Fprintf(os.Stderr, "verify %s: the same term on both sides (%d nodes)\n", fn.Name, termSize(asmTerm, map[*term]int{}))
		}
		return Verdict{Kind: VerdictProven, Message: fmt.Sprintf("asm unit %s: proven equal to its Oak body (the same term on both sides)%s", fn.Name, note)}
	}
	if termsEquivalent(truncate(asmTerm, width), truncate(oakTerm, width), width) {
		// The same term on both sides up to the width adapters' masks (a
		// quotient times a divisor, a 64-bit product, say, whose diagram
		// no budget affords): equal by structure before any diagram runs.
		return Verdict{Kind: VerdictProven, Message: fmt.Sprintf("asm unit %s: proven equal to its Oak body (the same term on both sides)%s", fn.Name, note)}
	}
	if wordsEqual(asmTerm, oakTerm, width) {
		// Ring and commutative identities modulo 2^w (products, reordered
		// sums/bitwise expressions): equal at the word level with zero BDDs.
		return Verdict{Kind: VerdictProven, Message: fmt.Sprintf("asm unit %s: proven equal to its Oak body (word-level normal form)%s", fn.Name, note)}
	}

	// The values read at shared symbolic addresses can be universally
	// quantified. Equality for all values also holds when those values
	// are the actual loads from memory.
	if escalatedNodeBudget() > 0 && decideAbstractingShared(constTerm(1, 1), asmTerm, oakTerm, lowering.declaredWidth, false) {
		return Verdict{Kind: VerdictProven, Message: fmt.Sprintf("asm unit %s: proven equal to its Oak body for all shared subexpression values%s", fn.Name, note)}
	}

	// Beyond the linear form: bit-blast both sides. Equal canonical nodes
	// for every bit is a proof at the bit level; a differing bit gives a
	// concrete counterexample; exceeding the node budget under every
	// variable order keeps the labeled evidence verdict. The orders run
	// together over the same terms and the first to decide stops the
	// others (decideLowered's pattern): a proof does not depend on the
	// order, and a body that is small under some order is decided in that
	// order's time.
	blasters := equalityBlasters(names, params, asmTerm, oakTerm)
	// The verdict is that of the smallest deciding diagram, whichever
	// order finished first (raceSmallest): a mismatch names one
	// counterexample for one body.
	decideUnder := func(_ int, bl *blaster) (Verdict, bool) {
		verdict, exceeded := blastEqual(bl, fn, names, asmTerm, oakTerm, domain, width, note)
		return verdict, !exceeded
	}
	if verdict, _, decided := raceSmallest(blasters, 0, decideUnder); decided {
		return verdict
	}
	// Past the budget under every order: a case split on the largest
	// branch, each case decided with the branches it settles pruned
	// (splitDecide). A proof there is a proof; a refutation or an
	// undecided case keeps the evidence verdict, the witnesses having
	// agreed.
	if holds, decided := splitDecide(constTerm(1, 1), asmTerm, adaptWidth(oakTerm, width), lowering.declaredWidth, nil, 0); decided && holds {
		return Verdict{Kind: VerdictProven, Message: fmt.Sprintf("asm unit %s: proven equal to its Oak body at the bit level (%d-bit result, under a case split on its branch conditions)%s", fn.Name, width, note)}
	}
	// A small equality past the budget under every order and the split
	// — the OS pilot's translate and unmap_page: two hundred term nodes of
	// 64-bit descriptor arithmetic over three memory reads, whose diagrams
	// close at eleven million nodes — is retried once under the escalated
	// budget a build opts into (OAK_VERIFY_BUDGET), the orders racing as
	// before. Only small terms claim the time: a large term past the
	// budget stays evidence.
	//
	// At most GOMAXPROCS orders run at once. Orders past the processor
	// count share processors without deciding sooner, and each holds a
	// diagram of up to the escalated budget: six orders at sixteen million
	// nodes held fifteen gigabytes and swapped a 7 GB host for an hour. An
	// order waiting for a processor still runs, to the size of the smallest
	// diagram that has decided (raceSmallest).
	if budget := escalatedNodeBudget(); budget > 0 && termSize(asmTerm, map[*term]int{})+termSize(oakTerm, map[*term]int{}) <= escalationTermNodes {
		escalated := equalityBlasters(names, params, asmTerm, oakTerm)
		for _, bl := range escalated {
			bl.withBudget(budget)
		}
		if verdict, _, decided := raceSmallest(escalated, runtime.GOMAXPROCS(0), decideUnder); decided {
			return verdict
		}
	}
	if abstractCalls {
		return Verdict{Kind: VerdictTrusted, Message: fmt.Sprintf("asm unit %s: not verified (abstract call applications remain undecided) — trusted per docs/spec/94-assembler.md §5", fn.Name)}
	}
	if !checked {
		return Verdict{Kind: VerdictTrusted, Message: fmt.Sprintf("asm unit %s: not verified (the bit-level decision exceeded its node budget, no completed witness in the input domain) — trusted per docs/spec/94-assembler.md §5", fn.Name)}
	}
	return Verdict{Kind: VerdictWitnessed, Message: fmt.Sprintf("asm unit %s: agrees with its Oak body on every witness input (evidence, not proof: the bit-level decision exceeded its node budget)", fn.Name)}
}

// equalityBlasters builds the variable orders for an equality: interleaved
// always; per-parameter blocks when there is more than one root parameter;
// each leaf's bits in a block of its own when the parameters are aggregate
// leaves or span elements (a lane-wise computation resolves each lane's
// contribution as its bits are read); control bits first when a proper
// subset of the parameters decides comparisons (a table lookup at a
// symbolic index is a selection, linear once the index is read).
func equalityBlasters(names []string, widths map[string]int, asmTerm, oakTerm *term) []*blaster {
	blasters := []*blaster{newBlaster(names, widths)}
	if paramGroups(names) > 1 {
		blasters = append(blasters, newGroupedBlaster(names, widths))
	}
	leaves := 0
	for _, name := range names {
		if rootParam(name) != name {
			leaves++
		}
	}
	if leaves > 1 {
		blasters = append(blasters, newBlockedBlaster(names, widths, func(name string) string { return name }, nil, "each leaf's bits in a block"))
	}
	control := controlParams([]*term{asmTerm, oakTerm})
	if len(control) > 0 && len(control) < len(names) {
		blasters = append(blasters, newControlFirstBlaster(names, widths, control))
	}
	selectors := selectorParams([]*term{asmTerm, oakTerm})
	if len(selectors) > 0 && len(selectors) < len(names) {
		blasters = append(blasters, newSelectorFirstBlaster(names, widths, selectors))
	}
	return blasters
}

// hasUninterpreted reports a term with an uninterpreted operation node
// (termFloat: a floating-point operation or an integer quotient).
func hasUninterpreted(t *term) bool {
	seen := map[*term]bool{}
	var walk func(t *term) bool
	walk = func(t *term) bool {
		if t == nil || seen[t] {
			return false
		}
		seen[t] = true
		if t.kind == termFloat || t.kind == termApply {
			return true
		}
		if walk(t.left) || walk(t.right) || walk(t.cond) {
			return true
		}
		for _, arg := range t.args {
			if walk(arg) {
				return true
			}
		}
		return false
	}
	return walk(t)
}

// blastEqual decides the equality under one variable order: proof, a
// counterexample, or the budget exceeded (also when another order finished
// first and stopped this one).
func blastEqual(bl *blaster, fn *Function, names []string, asmTerm, oakTerm, domain *term, width int, note string) (Verdict, bool) {
	asmBits := bl.blast(asmTerm)
	if os.Getenv("OAK_VERIFY_TRACE") != "" {
		fmt.Fprintf(os.Stderr, "verify %s: (%s) asm: %d term nodes, %d selects, %d bdd nodes, exceeded=%v\n", fn.Name, bl.label, termSize(asmTerm, map[*term]int{}), len(bl.selects), len(bl.bdd.nodes), bl.bdd.exceeded)
	}
	oakBits := bl.blast(oakTerm)
	if os.Getenv("OAK_VERIFY_TRACE") != "" {
		fmt.Fprintf(os.Stderr, "verify %s: (%s) oak: %d term nodes, %d selects, %d bdd nodes, exceeded=%v\n", fn.Name, bl.label, termSize(oakTerm, map[*term]int{}), len(bl.selects), len(bl.bdd.nodes), bl.bdd.exceeded)
	}
	if asmBits == nil || oakBits == nil || bl.bdd.exceeded {
		return Verdict{}, true
	}
	// The input domain joins the constraint a differing bit is judged
	// under, built once with the consistency constraint.
	inDomain := func() int {
		if domain == nil {
			return bddTrue
		}
		bits := bl.blast(domain)
		if bits == nil || len(bits) == 0 {
			return bddTrue
		}
		return bits[0]
	}
	// Element reads at different index terms are independent values in the
	// diagrams (sound for a proof); a differing bit is a counterexample
	// only under the reads' functional consistency (blaster.consistency),
	// which one memory can realize. The constraint is built only once a
	// bit differs: most bodies prove node for node without it.
	dom, domBuilt := bddTrue, false
	for i := 0; i < width; i++ {
		if asmBits[i] == oakBits[i] {
			continue
		}
		if !domBuilt {
			dom, domBuilt = inDomain(), true
			if bl.bdd.exceeded {
				return Verdict{}, true // the budget: another order may still decide
			}
		}
		differs := bl.apply(opAnd, dom, bl.apply(opXor, asmBits[i], oakBits[i]))
		if bl.bdd.exceeded {
			return Verdict{}, true // the budget: another order may still decide
		}
		if differs == bddFalse {
			continue // equal under the input domain
		}
		differs = bl.conjoinConsistency(differs)
		if bl.bdd.exceeded {
			return Verdict{}, true // the budget: another order may still decide
		}
		if differs == bddFalse {
			continue // equal under every memory, though not node for node
		}
		if theoremHasGeneralApplication(asmTerm, []*term{oakTerm, domain}) {
			// A model of an abstract call need not be realizable by its body.
			// Universal equalities still prove above; countermodels cannot refute.
			return Verdict{}, true
		}
		env := bl.counterexampleOf(differs)
		if asmTerm.eval(env) == oakTerm.eval(env) && (hasUninterpreted(asmTerm) || hasUninterpreted(oakTerm)) {
			// The diagrams abstract an uninterpreted operation — a quotient
			// at another width, or one under an arm the other side folds
			// away — as an independent value, so this counterexample is the
			// abstraction's, not the terms': the evaluation agrees on it.
			// The bit level cannot decide such a pair; the verdict is the
			// witness set's (asm/floats_ops.go, docs/spec/94-assembler.md
			// §8, the thirty-first increment).
			return Verdict{}, true
		}
		return Verdict{Kind: VerdictMismatch, Message: fmt.Sprintf("asm unit %s disagrees with its Oak body at %s (bit %d differs): asm yields %d, Oak yields %d (asm term %s; Oak term %s)", fn.Name, describeEnv(names, env), i, asmTerm.eval(env), oakTerm.eval(env), asmTerm, oakTerm), counterexample: env}, false
	}
	// The verdict's text does not name the variable order or its diagram's
	// size: the orders run together and the first to decide stops the
	// others, so which order that is, and how many nodes it had built,
	// follow the scheduler and not the body. One body has one text
	// (docs/spec/94-assembler.md, "One body, one verdict text"); the order
	// and the count are a trace line.
	if os.Getenv("OAK_VERIFY_TRACE") != "" || os.Getenv("OAK_NATIVE_TIMING") != "" {
		fmt.Fprintf(os.Stderr, "verify %s: the bit level decided under the order %q in %d BDD nodes\n", fn.Name, bl.label, len(bl.bdd.nodes))
	}
	return Verdict{Kind: VerdictProven, Message: fmt.Sprintf("asm unit %s: proven equal to its Oak body at the bit level (%d-bit result)%s", fn.Name, width, note)}, false
}

// collectParams gathers every parameter name a term mentions. Widths come
// from the declaration (declaredWidth), never from the use: truncation and
// zero-extension copy a parameter node at the use width while the value
// stays bounded by its declared width.
func collectParams(t *term, into map[string]bool) {
	collectParamsVisited(t, into, map[*term]bool{})
}

func collectParamsVisited(t *term, into map[string]bool, visited map[*term]bool) {
	if t == nil || visited[t] {
		return
	}
	visited[t] = true // terms are DAGs: visit every shared subterm once
	switch t.kind {
	case termParam:
		into[t.name] = true
		return
	case termConst:
		return
	}
	collectParamsVisited(t.cond, into, visited)
	collectParamsVisited(t.left, into, visited)
	collectParamsVisited(t.right, into, visited)
	for _, arg := range t.args {
		collectParamsVisited(arg, into, visited)
	}
}

// declaredWidth is the width a parameter's values are bounded by: a scalar
// parameter's contract width, 64 for a span base, 32 for a span length, the
// element width for a span element.
func (lo *oakLowering) declaredWidth(name string) int {
	if w, isScalar := lo.params[name]; isScalar {
		return w
	}
	if strings.HasSuffix(name, arm64UpperWordSuffix) {
		return 32
	}
	if strings.HasPrefix(name, globalParamPrefix) {
		if global, isGlobal := lo.globals[name[len(globalParamPrefix):]]; isGlobal {
			return cellWidth(global)
		}
	}
	if w, isFresh := lo.fresh[name]; isFresh {
		return w
	}
	if strings.HasPrefix(name, "&") {
		return 64
	}
	if strings.HasPrefix(name, "len(") {
		return 32
	}
	if bracket := strings.IndexByte(name, '['); bracket > 0 {
		if contract, isSpan := lo.spans[name[:bracket]]; isSpan {
			return contract.elemWidth
		}
		if memory, _, isElement := elementParam(name); isElement {
			if w, isLeaf := lo.recordLeafWidth(memory); isLeaf {
				return w
			}
		}
	}
	return 64
}

func describeEnv(names []string, env map[string]uint64) string {
	parts := make([]string, 0, len(names))
	for _, name := range names {
		if quantifierBound(name) {
			continue // a quantifier's binder: the body ranged over it
		}
		if freshNaNParam(name) {
			continue // an operation's NaN: the claim fails for every one
		}
		if name == witnessMemoryKey {
			continue // the memory the spans hold: describeWitness says it
		}
		parts = append(parts, fmt.Sprintf("%s=%d", name, env[name]))
	}
	return strings.Join(parts, ", ")
}

// collapseZeroFill replaces a result span's log by the zero marker once
// the log is nothing but zero stores at constant indices covering every
// element: the backend's fill of a value-less record in the result area
// (`stp xzr, xzr` over its words) has defined the whole memory, and the
// Oak side's declaration starts at the marker (declareReturnSlot). Until
// then the entry memory is the caller's, unknown.
func collapseZeroFill(state *symbolicState, fs frameSpan) {
	log := state.writes[fs.name]
	length := fs.size / fs.elem
	if int64(len(log)) < length {
		return
	}
	covered := make([]bool, length)
	count := int64(0)
	for _, w := range log {
		if w.memory != "" || w.guard != nil || w.index.kind != termConst || w.value.kind != termConst || w.value.value != 0 {
			return
		}
		k := int64(w.index.value & mask(32))
		if k < 0 || k >= length {
			return
		}
		if !covered[k] {
			covered[k] = true
			count++
		}
	}
	if count == length {
		state.writes[fs.name] = []*spanWrite{{memory: zeroMemory}}
	}
}

// resultSpanLoad reads size bytes at an entry-relative address inside a
// result span (resultSpanFields) as the elements' bytes side by side,
// little-endian, each through the log: the call summary's binding of a
// record argument held in the result area (frameRecordArgument) and
// every other reader of the area's slots see the span's contents. An
// address outside every result span, or off the element grid, is not
// this case.
func (x *pathExecutor) resultSpanLoad(state *symbolicState, addr, size int64) (*term, bool) {
	fs, off, in := x.spanRegionAt(state, addr)
	if !in || off%fs.elem != 0 || size%fs.elem != 0 || off+size > fs.size {
		return nil, false
	}
	width := int(fs.elem) * 8
	var value *term
	for e := int64(0); e < size/fs.elem; e++ {
		at := constTerm(uint64(off/fs.elem+e), 32)
		part := zeroExtend(x.noteRead(fs.name, len(state.writes[fs.name]), at, x.spanReader.memoryAt(state.writes[fs.name], at, x.element(fs.name, at, width))), int(size)*8)
		if e > 0 {
			part = binaryTerm("shl", part, constTerm(uint64(e*int64(width)), int(size)*8))
		}
		if value == nil {
			value = part
		} else {
			value = binaryTerm("or", value, part)
		}
	}
	return value, true
}

// resultSpanStore logs a store of size bytes at an entry-relative address
// inside a result span (resultSpanFields): one write per element, a wide
// value's bytes little-endian. False when the address is outside every
// result span or off the element grid.
func (x *pathExecutor) resultSpanStore(state *symbolicState, addr, size int64, value *term) bool {
	fs, off, in := x.spanRegionAt(state, addr)
	if !in || off%fs.elem != 0 || size%fs.elem != 0 || off+size > fs.size {
		return false
	}
	width := int(fs.elem) * 8
	for e := int64(0); e < size/fs.elem; e++ {
		part := value
		if e > 0 {
			part = binaryTerm("shr", zeroExtend(value, int(size)*8), constTerm(uint64(e*int64(width)), int(size)*8))
		}
		state.writes = appendWrite(state.writes, fs.name, constTerm(uint64(off/fs.elem+e), 32), truncate(part, width), nil)
	}
	return true
}

// spanRegionAt reports the span memory an entry-relative frame address
// falls in — a result span (the result area's large array field) or a
// frame span (an owned array's or a frame record's field's object) —
// and the byte offset within it: the one lookup the call summary's
// bindings, write-backs, and aliases use for an argument held in either.
func (x *pathExecutor) spanRegionAt(state *symbolicState, addr int64) (frameSpan, int64, bool) {
	if fs, off, in := x.resultSpanAt(addr); in {
		return fs, off, true
	}
	return x.frameSpanAt(addr + state.disp)
}

// verifyOnlyNames reports name among OAK_VERIFY_ONLY's comma-separated
// unit names (one solver build verifies several bodies under trace). An
// entry names a unit by its internal name or by the spelling a verdict
// line prints (ast.SourceSpelling): the spelling selects every unit that
// prints it, the internal name exactly one.
func verifyOnlyNames(only, name string) bool {
	spelled := ast.SourceSpelling(name)
	for _, each := range strings.Split(only, ",") {
		if each = strings.TrimSpace(each); each == name || each == spelled {
			return true
		}
	}
	return false
}

// lowerArithmetic lowers a saturating or trapping form of the checked
// arithmetic family (docs/spec/20-types.md section 11.1a), name spelling
// prim, op and kind, at the context width. A saturating form takes the
// bound on the side the exact result left (arithmeticOutcome), and a
// trapping form records the overflow as a trap obligation.
func (lo *oakLowering) lowerArithmetic(name, prim, op, kind string, e *ast.InvocationExpression, width int) (*term, string, bool) {
	wrapped, overflow, bound, n, signed, reason, ok := lo.arithmeticOutcome(name, prim, kind, e.Arguments)
	if !ok {
		return nil, reason, false
	}
	result := wrapped
	if op == "saturating" {
		result = iteTerm(overflow, bound, wrapped)
	} else {
		lo.addTrap(overflow)
	}
	if n < width {
		return extendTerm(result, n, width, signed), "", true
	}
	return truncate(result, width), "", true
}

// arithmeticOutcome lowers the two operands of a form of the checked
// arithmetic family at the named type's width n, both of that type, and
// returns the wrapped result, the overflow test, and the bound a
// saturating form takes. The wrapped result is the operator's; the
// overflow test says the exact result left the type's range: for an
// unsigned sum, a sum below an operand; for an unsigned difference, a
// subtrahend above the minuend; for a signed sum or difference, a sign the
// operands share (or, for a difference, the minuend's) that the result
// lost (Warren, Hacker's Delight, section 2-13); for a product, a wrapped
// value that does not extend back to the product at twice the width,
// which holds the exact product of two operands of up to 32 bits. The
// bound is on the side the exact result left: an unsigned sum or product
// leaves above, a difference below; a signed sum or difference leaves on
// the minuend's side, a product on the side of its exact sign.
func (lo *oakLowering) arithmeticOutcome(name, prim, kind string, args []ast.Expression) (wrapped, overflow, bound *term, n int, signed bool, reason string, ok bool) {
	n, signed, known := contractBits(&ast.Identifier{Value: prim})
	if !known || len(args) != 2 {
		return nil, nil, nil, 0, false, fmt.Sprintf("call to %s", name), false
	}
	if kind == "mul" && 2*n > 64 {
		return nil, nil, nil, 0, false, fmt.Sprintf("%s: whether a %d-bit product overflows (its high half is not modeled at the bit level)", name, n), false
	}
	operands := [2]*term{}
	for i, arg := range args {
		operand, reason, ok := lo.lower(arg, n)
		if !ok {
			return nil, nil, nil, 0, false, reason, false
		}
		operands[i] = truncate(operand, n)
	}
	a, b := operands[0], operands[1]
	zero := constTerm(0, n)
	most, least := constTerm(mask(n), n), zero
	if signed {
		most, least = constTerm(mask(n-1), n), constTerm(uint64(1)<<uint(n-1), n)
	}
	minuendSide := iteTerm(cmpTerm("lt", a, zero), least, most)
	switch kind {
	case "add":
		wrapped = binaryTerm("add", a, b)
		if signed {
			overflow = cmpTerm("lt", binaryTerm("and", binaryTerm("xor", a, wrapped), binaryTerm("xor", b, wrapped)), zero)
			bound = minuendSide
		} else {
			overflow = cmpTerm("lo", wrapped, a)
			bound = most
		}
	case "sub":
		wrapped = binaryTerm("sub", a, b)
		if signed {
			overflow = cmpTerm("lt", binaryTerm("and", binaryTerm("xor", a, b), binaryTerm("xor", a, wrapped)), zero)
			bound = minuendSide
		} else {
			overflow = cmpTerm("lo", a, b)
			bound = least
		}
	case "mul":
		wide := 2 * n
		product := binaryTerm("mul", extendTerm(a, n, wide, signed), extendTerm(b, n, wide, signed))
		wrapped = truncate(product, n)
		overflow = cmpTerm("ne", extendTerm(wrapped, n, wide, signed), product)
		bound = most
		if signed {
			bound = iteTerm(cmpTerm("lt", product, constTerm(0, wide)), least, most)
		}
	default:
		return nil, nil, nil, 0, false, fmt.Sprintf("call to %s", name), false
	}
	return wrapped, overflow, bound, n, signed, "", true
}

// saturatingConversion lowers {target}_saturating_{source} between integer
// types, the target strictly narrower and of the source's signedness
// (docs/spec/20-types.md section 11.1): the operand clamped to the target's
// range at the source's width, then its low bits.
func (lo *oakLowering) saturatingConversion(target, source string, operand ast.Expression, width int) (*term, string, bool) {
	n, signed, knownTarget := contractBits(&ast.Identifier{Value: target})
	m, sourceSigned, knownSource := contractBits(&ast.Identifier{Value: source})
	if !knownTarget || !knownSource || signed != sourceSigned || n >= m {
		return nil, fmt.Sprintf("call to %s_saturating_%s", target, source), false
	}
	value, reason, ok := lo.lower(operand, m)
	if !ok {
		return nil, reason, false
	}
	value = truncate(value, m)
	var clamped *term
	if signed {
		most := extendTerm(constTerm(mask(n-1), n), n, m, true)
		least := extendTerm(constTerm(uint64(1)<<uint(n-1), n), n, m, true)
		clamped = iteTerm(cmpTerm("gt", value, most), most, iteTerm(cmpTerm("lt", value, least), least, value))
	} else {
		most := constTerm(mask(n), m)
		clamped = iteTerm(cmpTerm("hi", value, most), most, value)
	}
	result := truncate(clamped, n)
	if n < width {
		return extendTerm(result, n, width, signed), "", true
	}
	return truncate(result, width), "", true
}

// checkedForm reports a call to a form of the checked family that yields
// Result[T, Overflow] (docs/spec/20-types.md sections 11.1 and 11.1a):
// `{prim}_checked_{add,sub,mul}` over two operands, or the checked
// conversion `{target}_checked_{source}` between integer types over one;
// result is T. A program function of the same spelling is that function.
func (lo *oakLowering) checkedForm(e *ast.InvocationExpression) (name, result string, ok bool) {
	ident, isIdent := e.Function.(*ast.Identifier)
	if !isIdent {
		return "", "", false
	}
	if _, isFunction := lo.functions[ident.Value]; isFunction {
		return "", "", false
	}
	if lo.refinementCall(e) {
		return "", "", false
	}
	if prim, op, _, isArithmetic := typechecker.ArithmeticParts(ident.Value); isArithmetic && op == "checked" && len(e.Arguments) == 2 {
		return ident.Value, prim, true
	}
	if target, op, source, isConversion := typechecker.ConversionParts(ident.Value); isConversion && op == "checked" && len(e.Arguments) == 1 {
		if _, _, isInteger := integerBits(target); isInteger {
			if _, _, isInteger := integerBits(source); isInteger {
				return ident.Value, target, true
			}
			// From a float, in the theorem decider (checkedFloatConversion).
			if lo.nans != nil && (source == "f32" || source == "f64") {
				return ident.Value, target, true
			}
		}
	}
	return "", "", false
}

// integerBits is the width and signedness of a fixed-width integer type
// name of up to 64 bits.
func integerBits(name string) (bits int, signed bool, ok bool) {
	if typechecker.IsFloatName(name) || typechecker.IsStorageFloatName(name) || name == "Bool" {
		return 0, false, false
	}
	return contractBits(&ast.Identifier{Value: name})
}

// checkedResultType is Result[T, Overflow], the instantiation the checker
// records for a checked form (typechecker.checkArithmeticFunction), under
// its name: Ok over T, Err over the Overflow union.
func (lo *oakLowering) checkedResultType(result string) (*oakType, bool) {
	n, _, known := integerBits(result)
	if !known {
		return nil, false
	}
	typ, ok := lo.namedType(typechecker.Instantiation{ADT: "Result", Args: []string{result, "Overflow"}}.MangledName())
	if !ok || typ.kind != oakADT {
		return nil, false
	}
	okVariant, hasOk := typ.variant("Ok")
	errVariant, hasErr := typ.variant("Err")
	if !hasOk || !hasErr || okVariant.payload == nil || okVariant.payload.kind != oakScalar || okVariant.payload.width != n ||
		errVariant.payload == nil || errVariant.payload.kind != oakADT || len(errVariant.payload.variants) == 0 {
		return nil, false
	}
	return typ, true
}

// checkedValue lowers a checked form (checkedForm) to its
// Result[T, Overflow]: Err(.Overflow) when the exact result is outside T,
// otherwise Ok of the result, which is then exact. The overflow tests are
// the saturating and trapping forms' (arithmeticOutcome) and the checked
// conversion's (checkedConversion). Under the Err tag the Ok payload holds
// the wrapped value, which no match reads.
func (lo *oakLowering) checkedValue(e *ast.InvocationExpression, typ *oakType) (*oakValue, string, bool) {
	name, result, _ := lo.checkedForm(e)
	want, ok := lo.checkedResultType(result)
	if !ok || typ == nil || typ.name != want.name {
		return nil, fmt.Sprintf("%s without its Result[%s, Overflow]", name, result), false
	}
	var value, overflow *term
	var reason string
	if prim, _, kind, isArithmetic := typechecker.ArithmeticParts(name); isArithmetic {
		value, overflow, _, _, _, reason, ok = lo.arithmeticOutcome(name, prim, kind, e.Arguments)
	} else {
		target, _, source, _ := typechecker.ConversionParts(name)
		value, overflow, reason, ok = lo.checkedConversion(name, target, source, e.Arguments[0])
	}
	if !ok {
		return nil, reason, false
	}
	okVariant, _ := want.variant("Ok")
	errVariant, _ := want.variant("Err")
	out := zeroValue(want)
	out.fields["tag"].scalar = iteTerm(overflow, constTerm(uint64(errVariant.tag), 32), constTerm(uint64(okVariant.tag), 32))
	out.fields[okVariant.name] = &oakValue{typ: okVariant.payload, scalar: truncate(value, okVariant.payload.width)}
	// .Overflow, the union's one variant, as the interpreter builds it.
	out.fields[errVariant.name].fields["tag"].scalar = constTerm(uint64(errVariant.payload.variants[0].tag), 32)
	return out, "", true
}

// checkedConversion lowers the operand of the checked conversion
// {target}_checked_{source} and returns the operand's low bits at the
// target's width and whether its value is outside the target's range
// (evaluator/conversions.go evalCheckedConversion, the C helper). The
// checker admits the conversion between integer types of one signedness,
// the target narrower (docs/spec/20-types.md section 11.1); in range, the
// low bits are the value. The bounds are saturatingConversion's.
func (lo *oakLowering) checkedConversion(name, target, source string, operand ast.Expression) (value, overflow *term, reason string, ok bool) {
	if source == "f32" || source == "f64" {
		return lo.checkedFloatConversion(name, target, source, operand)
	}
	n, signed, knownTarget := integerBits(target)
	m, sourceSigned, knownSource := integerBits(source)
	if !knownTarget || !knownSource || signed != sourceSigned || n >= m {
		return nil, nil, fmt.Sprintf("call to %s", name), false
	}
	v, reason, ok := lo.lower(operand, m)
	if !ok {
		return nil, nil, reason, false
	}
	v = truncate(v, m)
	var outside *term
	if signed {
		most := extendTerm(constTerm(mask(n-1), n), n, m, true)
		least := extendTerm(constTerm(uint64(1)<<uint(n-1), n), n, m, true)
		outside = binaryTerm("or", truncate(cmpTerm("gt", v, most), 1), truncate(cmpTerm("lt", v, least), 1))
	} else {
		outside = cmpTerm("hi", v, constTerm(mask(n), m))
	}
	return truncate(v, n), outside, "", true
}

// checkedFloatConversion lowers the operand of {target}_checked_f32 or
// {target}_checked_f64: it is Err where the trunc row traps (truncRangeTrap:
// NaN, or outside the target's open interval), else Ok of the float toward
// zero (floatToInteger), as evaluator/floats.go truncateFloatToInteger and
// checkedResult compute it. The operand takes the named source type, as
// floatConversionTrapping's does.
func (lo *oakLowering) checkedFloatConversion(name, target, source string, operand ast.Expression) (value, overflow *term, reason string, ok bool) {
	n, signed, knownTarget := integerBits(target)
	if !knownTarget {
		return nil, nil, fmt.Sprintf("call to %s", name), false
	}
	w := 32
	if source == "f64" {
		w = 64
	}
	x, reason, ok := lo.lower(operand, w)
	if !ok {
		return nil, nil, reason, false
	}
	outside := truncRangeTrap(x, w, n, signed)
	return floatToInteger(x, n, signed, false), outside, "", true
}

// aggregateOperandType is the record, array, or sum type an equality's
// operands have, from whichever names it: an aggregate local or a path
// into one, a call to a program function returning one, or a literal
// spelling its type (an array literal's, a record literal's, a qualified
// variant's). A bare variant (`.Equal`) takes the other operand's.
func (lo *oakLowering) aggregateOperandType(left, right ast.Expression) (*oakType, bool) {
	for _, operand := range [2]ast.Expression{left, right} {
		if literal, isArray := operand.(*ast.ArrayLiteral); isArray && literal.Type != nil {
			if typ, ok := lo.oakTypeOf(literal.Type); ok && typ.kind == oakArray {
				return typ, true
			}
		}
		if typ, ok := lo.aggregatePlaceType(operand); ok && typ.kind != oakScalar {
			return typ, true
		}
		if typ, ok := lo.aggregateRoot(operand); ok && typ.kind != oakScalar {
			return typ, true
		}
	}
	return nil, false
}

// aggregateEqual is the structural equality of two values of one type
// (lower.oak agg_eq, Oak.AggregateEquality): every leaf of a record or an
// array equal, a float leaf by IEEE equality (a NaN equals nothing, and
// +0.0 equals -0.0), and two values of a sum type equal when their tags
// are and, for each variant with a payload, their payloads are wherever
// the tag names that variant. Its result is one bit.
func aggregateEqual(left, right *oakValue) (*term, string, bool) {
	if left.hasSpan() || right.hasSpan() {
		return nil, "an equality over an array held in span memory", false
	}
	both := func(acc, next *term) *term {
		return binaryTerm("and", truncate(acc, 1), truncate(next, 1))
	}
	typ := left.typ
	switch typ.kind {
	case oakScalar:
		if typ.float {
			equal, ok := floatCompare("==", left.scalar, right.scalar, typ.width)
			if !ok {
				return nil, "a float equality", false
			}
			return truncate(equal, 1), "", true
		}
		return truncate(cmpTerm("eq", left.scalar, right.scalar), 1), "", true
	case oakRecord:
		acc := constTerm(1, 1)
		for _, f := range typ.fields {
			equal, reason, ok := aggregateEqual(left.fields[f.name], right.fields[f.name])
			if !ok {
				return nil, reason, false
			}
			acc = both(acc, equal)
		}
		return acc, "", true
	case oakArray:
		acc := constTerm(1, 1)
		for i := range left.elems {
			equal, reason, ok := aggregateEqual(left.elems[i], right.elems[i])
			if !ok {
				return nil, reason, false
			}
			acc = both(acc, equal)
		}
		return acc, "", true
	case oakADT:
		tag := left.fields["tag"].scalar
		acc := truncate(cmpTerm("eq", tag, right.fields["tag"].scalar), 1)
		for _, v := range typ.variants {
			if v.payload == nil {
				continue
			}
			equal, reason, ok := aggregateEqual(left.fields[v.name], right.fields[v.name])
			if !ok {
				return nil, reason, false
			}
			elsewhere := notTerm(truncate(cmpTerm("eq", tag, constTerm(uint64(v.tag), tag.width)), 1))
			acc = both(acc, binaryTerm("or", elsewhere, truncate(equal, 1)))
		}
		return acc, "", true
	}
	return nil, "an equality over a value outside the subset", false
}

// guardHolds is a refinement's predicate over value, a term of its base at
// width bits: one bit.
func (lo *oakLowering) guardHolds(guard Guard, value *term, width int, signed bool) (*term, string, bool) {
	saved := lo.locals
	lo.locals = map[string]*oakLocal{"value": {value: value, width: width, signed: signed}}
	savedPrimitiveScope := lo.primitiveScope
	// A refinement predicate cannot borrow the caller's lexical type scope.
	// Its implicit value binding is outside the inferred primitive fragment.
	lo.primitiveScope = map[string]ast.Expression{"value": nil}
	holds, reason, ok := lo.lowerCondition(guard.Predicate)
	lo.primitiveScope = savedPrimitiveScope
	lo.locals = saved
	return holds, reason, ok
}

// refinementHypothesis is what a value's refined leaves hold by their types
// (docs/spec/20-types.md section 12): each leaf of a refinement type
// satisfies its predicate. A payload's leaves hold it only where the tag
// names the payload's variant, since an inactive payload is no value of its
// type. A theorem over a parameter of a record with a refined field is
// about the values its type admits, as one over a refined parameter is
// (prove/prove.go forDecider), so this is its hypothesis.
func (lo *oakLowering) refinementHypothesis(v *oakValue) (*term, string, bool) {
	holds := constTerm(1, 1)
	if v == nil || v.typ == nil {
		return holds, "", true
	}
	both := func(acc, next *term) *term { return binaryTerm("and", truncate(acc, 1), truncate(next, 1)) }
	switch v.typ.kind {
	case oakScalar:
		if v.typ.refinement == "" {
			return holds, "", true
		}
		guard, known := lo.guards[v.typ.refinement]
		if !known {
			return nil, fmt.Sprintf("the refinement %s (not given to the decider)", v.typ.refinement), false
		}
		pred, reason, ok := lo.guardHolds(guard, v.scalar, v.typ.width, v.typ.signed)
		if !ok {
			return nil, fmt.Sprintf("the predicate of %s over a parameter's leaf, which contains %s", v.typ.refinement, reason), false
		}
		return truncate(pred, 1), "", true
	case oakRecord:
		for _, f := range v.typ.fields {
			field, reason, ok := lo.refinementHypothesis(v.fields[f.name])
			if !ok {
				return nil, reason, false
			}
			holds = both(holds, field)
		}
	case oakArray:
		for _, element := range v.elems {
			value, reason, ok := lo.refinementHypothesis(element)
			if !ok {
				return nil, reason, false
			}
			holds = both(holds, value)
		}
	case oakADT:
		tag := v.fields["tag"].scalar
		for _, variant := range v.typ.variants {
			if variant.payload == nil {
				continue
			}
			payload, reason, ok := lo.refinementHypothesis(v.fields[variant.name])
			if !ok {
				return nil, reason, false
			}
			elsewhere := notTerm(truncate(cmpTerm("eq", tag, constTerm(uint64(variant.tag), tag.width)), 1))
			holds = both(holds, binaryTerm("or", elsewhere, payload))
		}
	}
	return holds, "", true
}
