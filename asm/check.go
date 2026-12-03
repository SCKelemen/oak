package asm

import (
	"fmt"
	"math"
	"os"
	"reflect"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// Check enforces the seams of one asm function against its Oak declaration
// (docs/spec/94-assembler.md §2–§4). symbols is the set of Oak-visible
// function names a `b`/`bl` may target. Every finding is a hard error; the
// checker fails closed on anything it cannot prove.
//
// What is checked, linearly over the block:
//   - signature identity with the Oak declaration (structural);
//   - every parameter bound to its AAPCS64 contract register at the
//     parameter's width class, and nothing else bound;
//   - operand forms and width discipline per the instruction table;
//   - reads only of bound, written, sp, or zero registers (no uninitialized
//     reads); writes only to bound registers, the result register, or
//     declared clobbers; callee-saved registers refused in v1;
//   - flags consumers dominated by a producer on every path (calls and entries invalidate; a label keeps flags every predecessor arrives with);
//   - memory only through the declared sp frame, offsets bounds-checked
//     against `frame N` with the static sp displacement tracked through
//     pre/post-index and sp arithmetic, consistent at every label;
//   - `align N` regions whose instruction bytes fit N (every AArch64
//     instruction is 4 bytes, so the extent is exact);
//   - mrs/msr/eret only under the unit's `system` capability;
//   - the result register written before every `ret`; no `ret` from a
//     `never` function; no fall-through past the end.
func Check(fn *Function, decl *ast.FunctionStatement, symbols map[string]bool) []string {
	return checkWithFacts(fn, decl, symbols, nil)
}

// CheckWithFacts is Check with checked semantic propositions supplied by the
// compiler's typechecker. Instruction-local references remain untrusted: each
// must match this authority set and the exact memory operand and capacity it
// claims. Handwritten assembler continues to use Check and receives no such
// authority.
func CheckWithFacts(fn *Function, decl *ast.FunctionStatement, symbols map[string]bool, facts map[string]typechecker.IndexProof) []string {
	findings := checkWithFacts(fn, decl, symbols, facts)
	if observe := checkObserver.Load(); observe != nil && fn != nil {
		(*observe)(fn, len(findings) == 0)
	}
	return findings
}

func checkWithFacts(fn *Function, decl *ast.FunctionStatement, symbols map[string]bool, facts map[string]typechecker.IndexProof) []string {
	if fn == nil {
		return []string{"asm: cannot check a nil native function"}
	}
	// Every native seam must have an explicit ISA policy. In particular,
	// an unknown lane must not reach the historical AArch64 default.
	isa, ok := verifierISAFor(fn.Arch)
	if !ok {
		return []string{fmt.Sprintf("asm: unsupported native verifier architecture %q", fn.Arch)}
	}
	if isa.arch == ArchRV64 {
		return checkRV64(fn, decl, symbols)
	}
	// Guard facts across labels are a dataflow fixpoint: each pass assumes
	// a guard state at every label, records the meet of the states that
	// actually arrive there (by fall-through and by every branch, forward
	// or backward), and the passes repeat until the assumptions are exactly
	// the arrivals. The first pass assumes everything (top); facts only
	// shrink, so the iteration terminates. Only the stable pass reports.
	var labelIn map[string]*guardState
	for pass := 0; pass < maxGuardPasses; pass++ {
		c := runPass(fn, decl, symbols, facts, labelIn, false)
		if len(c.errors) != 0 && c.labelArrive == nil {
			return c.errors // signature errors: nothing to iterate
		}
		if labelIn != nil && guardStatesEqual(labelIn, c.labelArrive) {
			return dischargeByVersion(fn, decl, symbols, facts, labelIn, c)
		}
		labelIn = c.labelArrive
	}
	// Past the cap: the conservative pass forgets every guard at every
	// label (a sound assumption, the pre-fixpoint behavior).
	return runPass(fn, decl, symbols, facts, nil, true).errors
}

// checkedTableSources reconstructs only the narrow source identity needed by
// dynamic checked-index facts. A name is usable when the body contains exactly
// one declaration `name = view(&TABLE)` (or span), TABLE is a constant data
// symbol in this machine body, and no assignment can retarget name. Shadowing,
// mutation, unfamiliar borrow expressions, and missing table metadata all
// fail closed by leaving the name unmapped.
func checkedTableSources(fn *Function, decl *ast.FunctionStatement) map[string]string {
	out := map[string]string{}
	if fn == nil || decl == nil {
		return out
	}
	candidates := map[string]string{}
	invalid := map[string]bool{}
	declarations := map[string]int{}
	walkASTNodes(decl, func(node ast.Node) {
		switch node := node.(type) {
		case *ast.VariableDeclaration:
			if node.Name == nil {
				return
			}
			name := node.Name.Value
			declarations[name]++
			if declarations[name] > 1 {
				invalid[name] = true
			}
			symbol, ok := checkedBorrowedTable(node.Value)
			if !ok {
				return
			}
			if _, known := fn.Tables[symbol]; !known {
				return
			}
			candidates[name] = symbol
		case *ast.AssignmentStatement:
			if node.Name != nil {
				invalid[node.Name.Value] = true
			}
		}
	})
	for name, symbol := range candidates {
		if !invalid[name] {
			out[name] = symbol
		}
	}
	return out
}

func checkedBorrowedTable(expr ast.Expression) (string, bool) {
	call, ok := expr.(*ast.InvocationExpression)
	if !ok || len(call.Arguments) != 1 {
		return "", false
	}
	callee, ok := call.Function.(*ast.Identifier)
	if !ok || callee.Value != "view" && callee.Value != "span" {
		return "", false
	}
	borrow, ok := call.Arguments[0].(*ast.PrefixExpression)
	if !ok || borrow.Operator != "&" {
		return "", false
	}
	owner, ok := borrow.Right.(*ast.Identifier)
	if !ok {
		return "", false
	}
	return "data_" + owner.Value, true
}

// walkASTNodes visits the checked AST through exported fields. Parser ASTs are
// acyclic, but pointer identity is still tracked so caches or future sharing
// cannot make this authority-building walk recurse indefinitely.
func walkASTNodes(node ast.Node, visit func(ast.Node)) {
	seen := map[uintptr]bool{}
	var walk func(reflect.Value)
	walk = func(value reflect.Value) {
		switch value.Kind() {
		case reflect.Interface:
			if !value.IsNil() {
				walk(value.Elem())
			}
		case reflect.Ptr:
			if value.IsNil() || seen[value.Pointer()] {
				return
			}
			seen[value.Pointer()] = true
			if current, ok := value.Interface().(ast.Node); ok {
				visit(current)
			}
			walk(value.Elem())
		case reflect.Struct:
			for field := 0; field < value.NumField(); field++ {
				if value.Type().Field(field).IsExported() {
					walk(value.Field(field))
				}
			}
		case reflect.Slice, reflect.Array:
			for index := 0; index < value.Len(); index++ {
				walk(value.Index(index))
			}
		}
	}
	walk(reflect.ValueOf(node))
}

// maxGuardPasses caps the fixpoint iteration.
const maxGuardPasses = 16

func runPass(fn *Function, decl *ast.FunctionStatement, symbols map[string]bool, facts map[string]typechecker.IndexProof, labelIn map[string]*guardState, forgetAtLabels bool) *checker {
	c := &checker{fn: fn, symbols: symbols, checkedFacts: facts, semanticTables: checkedTableSources(fn, decl), labelIn: labelIn, forgetAtLabels: forgetAtLabels}
	c.checkSignature(decl)
	if len(c.errors) != 0 {
		return c
	}
	c.labelArrive = map[string]*guardState{}
	c.labelVersions = map[string][]*guardState{}
	c.bindContract()
	c.declareClobbers()
	c.walk()
	return c
}

// guardState is the abstract register state at a program point — every
// register-keyed fact the checker holds: per span base register the span
// it addresses (element size, writability, the registers holding its
// length, the proven minimum length), per index register its bound, per
// register the frame address, constant, region, global page or address,
// slack, subslice, length-equality, sum, upper, and midpoint facts it
// holds, and whether flags are valid. A label holds exactly the state
// every predecessor carries (meetGuards): a fact a back edge does not
// carry — a length register rewritten inside the loop, a span base
// advanced — is not assumed at the header.
type guardState struct {
	spans    map[int]*spanImage
	idx      map[int]idxFact
	frame    map[int]int64
	consts   map[int]int64
	regions  map[int]region
	pages    map[int]string
	addrs    map[int]string
	slack    map[int]slackFact
	slotIdx  map[int64]idxFact
	le       map[int]int
	diff     map[int]diffFact
	sub      map[int]subFact
	lenEqual map[int]int
	sums     map[int]sumFact
	upper    map[int]upperFact
	mid      map[int]midFact
	// written, writtenV, writtenP: the registers initialized on every
	// path arriving here. These belong in the label's state for the same
	// reason every fact above does, and were read linearly before: the
	// walk visits items in textual order, so a call sitting between a
	// branch and the label it jumps to cleared the caller-saved registers
	// for the code after the label, on a path that never reaches it. That
	// refused bodies whose reads are dominated by their writes
	// (docs/spec/94-assembler.md §9.an).
	written  map[int]bool
	writtenV map[int]bool
	writtenP map[int]bool
	// flags: NZCV was produced on every path arriving here (a cmp, subs,
	// adds, or another producer with no call or entry between), so a
	// b.cond right after the label consumes flags a dominating producer
	// set — the compare a conditional chain's else arm repeats is reused
	// (docs/spec/94-assembler.md §9 "Condition selection").
	flags bool
}

// spanImage is a span fact's value: what a base register addresses.
type spanImage struct {
	lenReg   int
	elem     int64
	writable bool
	record   string
	hasMin   bool
	minLen   int64
	lens     map[int]bool
}

func (img *spanImage) equal(other *spanImage) bool {
	return img.lenReg == other.lenReg && img.elem == other.elem && img.writable == other.writable && img.record == other.record && img.hasMin == other.hasMin && img.minLen == other.minLen && equalSet(img.lens, other.lens)
}

func newGuardState() *guardState {
	return &guardState{spans: map[int]*spanImage{}, idx: map[int]idxFact{}, frame: map[int]int64{}, consts: map[int]int64{}, regions: map[int]region{}, pages: map[int]string{}, addrs: map[int]string{}, slack: map[int]slackFact{}, slotIdx: map[int64]idxFact{}, le: map[int]int{}, diff: map[int]diffFact{}, sub: map[int]subFact{}, lenEqual: map[int]int{}, sums: map[int]sumFact{}, upper: map[int]upperFact{}, mid: map[int]midFact{}, written: map[int]bool{}, writtenV: map[int]bool{}, writtenP: map[int]bool{}}
}

func (c *checker) guardSnapshot() *guardState {
	gs := newGuardState()
	for base, fact := range c.spans {
		gs.spans[base] = &spanImage{lenReg: fact.lenReg, elem: fact.elem, writable: fact.writable, record: fact.record, hasMin: fact.hasMin, minLen: fact.minLen, lens: copyMap(fact.lenRegs)}
	}
	gs.idx = copyMap(c.idxFacts)
	gs.slotIdx = copyMap(c.slotIdx)
	gs.frame = copyMap(c.frameAddrs)
	gs.consts = copyMap(c.constFacts)
	gs.regions = copyMap(c.regions)
	gs.pages = copyMap(c.globalPages)
	gs.addrs = copyMap(c.globalAddrs)
	gs.slack = copyMap(c.slackFacts)
	gs.le = copyMap(c.leFacts)
	gs.diff = copyMap(c.diffFacts)
	gs.sub = copyMap(c.subFacts)
	gs.lenEqual = copyMap(c.lenEqual)
	gs.sums = copyMap(c.sumFacts)
	gs.upper = copyMap(c.upper)
	gs.mid = copyMap(c.mid)
	gs.written = copyMap(c.written)
	gs.writtenV = copyMap(c.writtenV)
	gs.writtenP = copyMap(c.writtenP)
	gs.flags = c.flagsValid
	return gs
}

// applyGuards installs a label's state: exactly the facts it holds.
func (c *checker) applyGuards(gs *guardState) {
	c.spans = map[int]*spanFact{}
	for base, img := range gs.spans {
		c.spans[base] = &spanFact{lenReg: img.lenReg, elem: img.elem, writable: img.writable, record: img.record, hasMin: img.hasMin, minLen: img.minLen, lenRegs: copyMap(img.lens)}
	}
	c.idxFacts = copyMap(gs.idx)
	c.slotIdx = copyMap(gs.slotIdx)
	// A materialized condition is not carried through the meet: a
	// boolean tested after a label proves nothing (the join's other
	// predecessors may have written it).
	c.condFacts = map[int]condFact{}
	c.frameAddrs = copyMap(gs.frame)
	c.constFacts = copyMap(gs.consts)
	c.regions = copyMap(gs.regions)
	c.globalPages = copyMap(gs.pages)
	c.globalAddrs = copyMap(gs.addrs)
	c.slackFacts = copyMap(gs.slack)
	c.leFacts = copyMap(gs.le)
	c.diffFacts = copyMap(gs.diff)
	c.subFacts = copyMap(gs.sub)
	c.lenEqual = copyMap(gs.lenEqual)
	c.sumFacts = copyMap(gs.sums)
	c.upper = copyMap(gs.upper)
	c.mid = copyMap(gs.mid)
	c.written = copyMap(gs.written)
	c.writtenV = copyMap(gs.writtenV)
	c.writtenP = copyMap(gs.writtenP)
	c.pendingCmp = cmpFact{}
	c.pendingCcmp = ccmpFact{}
	c.flagsValid = gs.flags
}

// meetGuards is the intersection of two states: a span at a base only when
// both sides address a span of the same element size and writability there,
// with the length registers both hold and the smaller of the two proven
// minimums (Oak.Assembler.meet_sound); every other register-keyed fact
// only when both sides agree. An upper fact one side states is kept when
// the other side proves it another way: the register and the referent
// hold constants in the relation, or both hold one span's length.
func meetGuards(a, b *guardState) *guardState {
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}
	out := newGuardState()
	for base, imgA := range a.spans {
		imgB, ok := b.spans[base]
		if !ok || imgA.elem != imgB.elem || imgA.writable != imgB.writable || imgA.record != imgB.record {
			continue
		}
		lens := map[int]bool{}
		for reg := range imgA.lens {
			if imgB.lens[reg] {
				lens[reg] = true
			}
		}
		primary := -1
		if lens[imgA.lenReg] {
			primary = imgA.lenReg
		} else {
			for reg := range lens {
				if primary < 0 || reg < primary {
					primary = reg
				}
			}
		}
		img := &spanImage{lenReg: primary, elem: imgA.elem, writable: imgA.writable, record: imgA.record, lens: lens}
		if imgA.hasMin && imgB.hasMin {
			img.hasMin = true
			img.minLen = min(imgA.minLen, imgB.minLen)
		}
		out.spans[base] = img
	}
	out.idx = meetIdx(a, b)
	out.frame = meetMap(a.frame, b.frame)
	out.consts = meetMap(a.consts, b.consts)
	out.regions = meetMap(a.regions, b.regions)
	out.pages = meetMap(a.pages, b.pages)
	out.addrs = meetMap(a.addrs, b.addrs)
	out.slack = meetMap(a.slack, b.slack)
	out.slotIdx = meetMap(a.slotIdx, b.slotIdx)
	out.le = meetMap(a.le, b.le)
	out.diff = meetMap(a.diff, b.diff)
	out.sub = meetMap(a.sub, b.sub)
	out.lenEqual = meetMap(a.lenEqual, b.lenEqual)
	out.sums = meetMap(a.sums, b.sums)
	out.mid = meetMap(a.mid, b.mid)
	// A register counts as initialized after the label only when every
	// path into it initialized the register.
	out.written = meetMap(a.written, b.written)
	out.writtenV = meetMap(a.writtenV, b.writtenV)
	out.writtenP = meetMap(a.writtenP, b.writtenP)
	for reg, u := range a.upper {
		if b.holdsUpper(reg, u) {
			out.upper[reg] = u
		}
	}
	for reg, u := range b.upper {
		if _, kept := out.upper[reg]; !kept && a.holdsUpper(reg, u) {
			out.upper[reg] = u
		}
	}
	out.flags = a.flags && b.flags
	return out
}

// meetIdx meets the index facts: a fact both paths state survives, and so
// does a register bound one path states (`wI < wB`) when the other path
// states the same index below a constant that wB holds at least (`wI <
// K`, wB = K' >= K) — the entry of a bottom-tested loop compares the
// index against a bound register still holding its initial constant,
// which the compare recorded as an immediate (cmpFact.imm), while the
// back edge compares it against the bound as a register; both prove the
// register form (Oak.Assembler.index_access; the constant side by
// transitivity, Oak.Assembler.index_below_const_bound).
func meetIdx(a, b *guardState) map[int]idxFact {
	out := map[int]idxFact{}
	for reg, fa := range a.idx {
		fb, ok := b.idx[reg]
		if !ok {
			continue
		}
		if fa == fb {
			out[reg] = fa
			continue
		}
		if f, ok := reconcileIdx(a, fa, b, fb); ok {
			out[reg] = f
		} else if f, ok := reconcileIdx(b, fb, a, fa); ok {
			out[reg] = f
		}
	}
	return out
}

// reconcileIdx: constState proves the index below the constant of
// constFact; regFact (the other path's) bounds it by a register that on
// constState holds a constant at least as large. The register fact then
// holds on both paths.
func reconcileIdx(constState *guardState, constFact idxFact, regState *guardState, regFact idxFact) (idxFact, bool) {
	if constFact.boundReg >= 0 || constFact.slack || regFact.boundReg < 0 || regFact.slack || regFact.bound != 0 {
		return idxFact{}, false
	}
	k, isConst := constState.consts[regFact.boundReg]
	if !isConst || k < constFact.bound {
		return idxFact{}, false
	}
	return regFact, true
}

// holdsUpper reports whether the state proves value(reg) <=
// value(u.ref) / u.div: it states the fact, the two registers hold
// constants in that relation, or both hold one span's length (reg = ref).
func (gs *guardState) holdsUpper(reg int, u upperFact) bool {
	if have, ok := gs.upper[reg]; ok && have == u {
		return true
	}
	if k, ok := gs.consts[reg]; ok {
		if kr, okr := gs.consts[u.ref]; okr && k >= 0 && kr >= 0 && k <= kr/u.divisor() {
			return true
		}
	}
	for _, img := range gs.spans {
		if img.lens[reg] && img.lens[u.ref] {
			return true
		}
	}
	return false
}

// arrive records a state reaching a label: the meet, which the fixpoint
// iterates on, and the distinct arriving states themselves, up to
// maxLabelVersions of them, which block versioning by fact context reads
// (docs/notes/implementation-literature-2026-09.md §5).
func (c *checker) arrive(label string) {
	if c.labelArrive == nil {
		return
	}
	state := c.guardSnapshot()
	c.labelArrive[label] = meetGuards(c.labelArrive[label], state)
	if c.labelVersions == nil {
		return
	}
	held := c.labelVersions[label]
	for _, seen := range held {
		if seen.equal(state) {
			return
		}
	}
	if len(held) < maxLabelVersions {
		c.labelVersions[label] = append(held, state)
	}
}

// maxLabelVersions caps the arriving states kept per label, and
// maxVersionPasses the extra checker passes block versioning may run for
// one body: the passes only ever discharge findings, so the caps cost
// reach, never soundness.
const (
	maxLabelVersions = 3
	maxVersionPasses = 6
)

// dischargeByVersion is the second chance for a body the meet refused
// (docs/spec/94-assembler.md, "Block versioning by fact context"). The
// meet at a label keeps only what every predecessor carries, so a fact
// that holds on one path into a join is lost and an access after it is
// refused. For each label that more than one distinct state reaches, the
// body is checked again once per state, entering that label with it; a
// finding absent from every one of those passes held only under the meet,
// and is discharged. Findings are only ever removed, so a body the meet
// admits is unaffected, and one the versions admit is admissible under
// every state that actually arrives.
func dischargeByVersion(fn *Function, decl *ast.FunctionStatement, symbols map[string]bool, facts map[string]typechecker.IndexProof, labelIn map[string]*guardState, stable *checker) []string {
	findings := stable.errors
	if os.Getenv("OAK_CHECK_TRACE") != "" {
		fmt.Fprintf(os.Stderr, "DBG %s: meet findings %v\n", fn.Name, findings)
		for label, versions := range stable.labelVersions {
			fmt.Fprintf(os.Stderr, "DBG   label %s has %d version(s)\n", label, len(versions))
		}
	}
	if len(findings) == 0 || len(stable.labelVersions) == 0 || !anyJoinSensitive(findings) {
		// Only a guard the meet could have lost is worth re-checking. A
		// body refused for its shape — an undeclared write, an
		// uninitialized read, a base the checker cannot place — is refused
		// in every context, and measuring said so: on the stdlib-bearing
		// program those are the overwhelming majority of findings, so the
		// extra passes run on the few bodies they can help and nowhere
		// else.
		return findings
	}
	labels := make([]string, 0, len(stable.labelVersions))
	for label, versions := range stable.labelVersions {
		if len(versions) > 1 {
			labels = append(labels, label)
		}
	}
	sort.Strings(labels)
	passes := 0
	for _, label := range labels {
		versions := stable.labelVersions[label]
		if passes+len(versions) > maxVersionPasses {
			break
		}
		perVersion := make([][]string, 0, len(versions))
		for _, version := range versions {
			passes++
			perVersion = append(perVersion, runVersionPass(fn, decl, symbols, facts, labelIn, label, version).errors)
		}
		if os.Getenv("OAK_CHECK_TRACE") != "" {
			fmt.Fprintf(os.Stderr, "DBG   %s: per-version findings %v\n", label, perVersion)
		}
		findings = dischargeAbsent(findings, perVersion)
		if len(findings) == 0 {
			return findings
		}
	}
	return findings
}

// joinSensitiveFindings are the refusals a guard lost at a join can
// explain: an access whose index or length fact is missing or belongs to
// another register, and a base whose region the meet dropped.
var joinSensitiveFindings = []string{
	"without a dominating index guard",
	"without a dominating constant index guard",
	"which is not this span's length register",
	"proven minimum length",
	"go through the declared sp frame or a bound span base",
	"outside the declared",
	"past the declared",
}

func anyJoinSensitive(findings []string) bool {
	for _, finding := range findings {
		for _, kind := range joinSensitiveFindings {
			if strings.Contains(finding, kind) {
				return true
			}
		}
	}
	return false
}

// dischargeAbsent keeps a finding when some version pass also reports one
// at the same place, and discharges it when none does. The place, not the
// wording, is what matters: a context with more facts may refuse the same
// access for a different reason, and that is still a refusal. A place no
// version pass reports is either admissible under every arriving state or
// unreachable under each of them, and either way the meet alone refused
// it.
func dischargeAbsent(findings []string, perVersion [][]string) []string {
	refused := map[string]bool{}
	for _, version := range perVersion {
		for _, finding := range version {
			refused[findingPlace(finding)] = true
		}
	}
	kept := make([]string, 0, len(findings))
	for _, finding := range findings {
		if refused[findingPlace(finding)] {
			kept = append(kept, finding)
		}
	}
	return kept
}

// findingPlace is a finding's `function:line` prefix, the place it names.
func findingPlace(finding string) string {
	first := strings.Index(finding, ":")
	if first < 0 {
		return finding
	}
	second := strings.Index(finding[first+1:], ":")
	if second < 0 {
		return finding
	}
	return finding[:first+1+second]
}

// runVersionPass checks the body with one label entered at one of the
// states that reach it, rather than at the meet, and with the regions
// this context cannot reach left unchecked (contextDead).
func runVersionPass(fn *Function, decl *ast.FunctionStatement, symbols map[string]bool, facts map[string]typechecker.IndexProof, labelIn map[string]*guardState, label string, version *guardState) *checker {
	c := &checker{fn: fn, symbols: symbols, checkedFacts: facts, semanticTables: checkedTableSources(fn, decl), labelIn: labelIn, pinnedLabel: label, pinnedState: version}
	c.checkSignature(decl)
	if len(c.errors) != 0 {
		return c
	}
	c.bindContract()
	c.declareClobbers()
	c.walk()
	return c
}

func guardStatesEqual(a, b map[string]*guardState) bool {
	if len(a) != len(b) {
		return false
	}
	for name, ga := range a {
		gb, ok := b[name]
		if !ok || !ga.equal(gb) {
			return false
		}
	}
	return true
}

func (gs *guardState) equal(other *guardState) bool {
	if len(gs.spans) != len(other.spans) || gs.flags != other.flags {
		return false
	}
	for base, img := range gs.spans {
		if o, ok := other.spans[base]; !ok || !img.equal(o) {
			return false
		}
	}
	return equalMap(gs.idx, other.idx) && equalMap(gs.frame, other.frame) && equalMap(gs.consts, other.consts) &&
		equalMap(gs.regions, other.regions) && equalMap(gs.pages, other.pages) && equalMap(gs.addrs, other.addrs) &&
		equalMap(gs.slack, other.slack) && equalMap(gs.slotIdx, other.slotIdx) && equalMap(gs.le, other.le) && equalMap(gs.diff, other.diff) && equalMap(gs.sub, other.sub) &&
		equalMap(gs.lenEqual, other.lenEqual) && equalMap(gs.sums, other.sums) && equalMap(gs.upper, other.upper) && equalMap(gs.mid, other.mid) &&
		equalMap(gs.written, other.written) && equalMap(gs.writtenV, other.writtenV) && equalMap(gs.writtenP, other.writtenP)
}

type checker struct {
	fn      *Function
	symbols map[string]bool
	errors  []string
	// checkedFacts is the semantic authority supplied separately from the
	// lowered body. A CheckedFactRef in an instruction has no force unless
	// it exactly matches an entry here.
	checkedFacts map[string]typechecker.IndexProof
	// semanticTables is independently recovered from the checked Oak body:
	// an unshadowed, never-reassigned local `v = view(&TABLE)` maps v to
	// the exact constant-data symbol the machine region addresses. Dynamic
	// extent facts have no authority without this second identity check.
	semanticTables map[string]string

	// contract
	paramClass    map[string]RegClass // parameter -> width class
	paramRegister map[string]int      // parameter -> contract register number
	paramView     map[string]string   // parameter -> "s"/"d" for f32/f64, "" otherwise
	resultClass   RegClass
	hasResult     bool
	never         bool

	// authority
	bound     map[int]bool // register numbers bound to parameters
	clobbered map[int]bool // declared clobbers (general file)
	clobberV  map[int]bool // declared vector clobbers (v and z)
	clobberP  map[int]bool // declared predicate clobbers (p and pn)
	// The streaming-mode and ZA state (asm/isa_sme.go): tracked along the
	// block from smstart/smstop; vZeroed marks that a mode switch zeroed
	// the vector registers since entry, so a bound vector is gone.
	sm, za  bool
	vZeroed bool
	// spans: base register number -> the span it points at (typed pointer
	// parameters); guard facts live here and die with any write to the
	// base or length register, any label, and any call.
	spans      map[int]*spanFact
	spanParams map[string]spanParam
	pendingCmp cmpFact
	// pendingCcmp: the conditional compare the previous instruction was,
	// with the compare before it: `cmp; ccmp R, #k, #nzcv, c; b.eq back`
	// (machine.FuseExits) carries the compare's fact under c to the taken
	// path, as `b.c back` would.
	pendingCcmp ccmpFact
	// idxFacts: index register -> the bound a dominating guard proved it
	// below (`cmp wI, wL` / `cmp wI, #K` then `b.hs <exit>`); they die with
	// any write to the index or bound register, any label, and any call.
	idxFacts   map[int]idxFact
	slackFacts map[int]slackFact
	condFacts  map[int]condFact
	// slotIdx: the index fact of the value a 4-byte frame slot holds, by
	// entry-relative address — the guard of a value stored there or loaded
	// from it. A reload of the slot carries the fact, since the value is
	// the same one the guard tested (Oak.Assembler.guard_through_slot):
	// the lowering loads a record field once to guard it and again to
	// index by it. Dropped when the slot is written, when any store the
	// checker cannot place runs, at labels the fixpoint's meet does not
	// carry it to, and at calls.
	slotIdx map[int64]idxFact
	// loadedFrom: the 4-byte frame slot a w register was loaded from and
	// which nothing has written since, so the register still holds the
	// slot's value. A guard on the register is therefore a guard on the
	// slot's value (slotIdx), which the next load of it carries.
	loadedFrom map[int]int64
	// frameAddrs: register -> the frame address it holds, relative to the
	// entry sp (`add xN, sp, #imm`): the base of an owned array in the
	// frame. Memory through it is checked against the declared frame like
	// `[sp, #imm]`; the fact dies with a write to the register, a label, or
	// a call.
	frameAddrs map[int]int64
	// compositeParams: record parameters (asm.Composite) and how they
	// arrive: up to 16 bytes as ceil(size/8) consecutive x registers, larger
	// as one x register addressing the caller's copy.
	compositeParams map[string]compositeParam
	// stackParams: the parameters beyond the register contract, by the
	// entry-relative offset of their first word (asm.LayoutArguments);
	// stackArgs the area's size. A load from the area binds what it reads.
	stackParams map[int64]stackParam
	stackArgs   int64
	// stackSpanFacts: the span facts created from a stack span's base word,
	// so the length word's load joins them.
	stackSpanFacts map[string][]*spanFact
	// regions: register -> a memory extent it addresses: a record argument
	// beyond 16 bytes (read-only, the caller's copy) or the indirect result
	// area in x8 (writable). Memory through it is admitted as [xN, #off]
	// inside the extent; the fact dies with a write to the register or a
	// call and copies through `mov xD, xS`.
	regions map[int]region
	// globalPages / globalAddrs: register -> the global whose page address
	// (`adrp xN, G`) or whose address (`add xA, xN, :lo12:G` over that
	// page) it holds; a memory access through the latter is the global's
	// cell at its scalar width (docs/spec/94-assembler.md §9). Both die
	// with a write to the register and at a call.
	globalPages map[int]string
	globalAddrs map[int]string
	// resultRegs: a composite result's chunk count in x0/x1 (1 for scalars);
	// resultIndirect: the result is written through x8.
	resultRegs     int
	resultIndirect bool
	// The derived-span idiom (subslice): `cmp wS, wL; b.hi <trap>` proves
	// wS <= wL (leFacts[S] = L); `sub wT, wL, wS` under it makes wT = wL - wS
	// (diffFacts[T]); `cmp wN, wT; b.hi <trap>` proves wN <= wL - wS
	// (subFacts[N]); then `add xD, xB, wS, uxtw #s` over the span at xB with
	// length wL derives the span at xD of length wN: every index i < wN has
	// wS + i < wL. The facts die with a write to any register involved, at
	// labels, and at calls.
	leFacts   map[int]int
	diffFacts map[int]diffFact
	subFacts  map[int]subFact
	// lenEqual: `cmp wA, wB; b.ne <exit>` proves wA = wB on the fall-through
	// path, so an index guarded below one is below the other — the
	// guard of a second span walked in step with the first (`len(a) ==
	// len(b) ? { ... a[i] ... b[i] ... }`, Oak.Assembler.index_under_equal_len).
	// Dies with a write to either register, at labels, and at calls.
	lenEqual map[int]int
	// sumFacts: w register -> the index register and constant it is the
	// sum of (`add wS, wI, #K`), so that `cmp wL, wS; b.lo <exit>` over a
	// span's length wL proves wI + K <= len on the fall-through — the
	// guard `len(v) >= i + K` spelled as the generator spells it
	// (Oak.Assembler.sum_guard_slack). Dies like the other guard facts.
	sumFacts map[int]sumFact
	// upper, mid: the bounds-through-arithmetic facts (asm/bounds_arith.go):
	// value(reg) <= value(ref) >> shift, and a midpoint difference.
	upper map[int]upperFact
	mid   map[int]midFact
	// constFacts: w register -> the constant a `movz`/`mov` just put in it
	// (the stride of an array of records for `umaddl`); dies with a write,
	// at labels, and at calls.
	constFacts map[int]int64
	// The label fixpoint: assumed guard states entering each label (nil on
	// the first, optimistic pass), the meet of the states arriving there
	// during this pass, and the conservative fallback that forgets all.
	labelIn       map[string]*guardState
	labelVersions map[string][]*guardState
	// pinnedLabel and pinnedState are block versioning's context: the
	// label this pass enters with one arriving state instead of the meet.
	// contextDead marks a region this context cannot reach, whose items
	// are not checked (a branch this context decides).
	pinnedLabel    string
	pinnedState    *guardState
	contextDead    bool
	labelArrive    map[string]*guardState
	forgetAtLabels bool
	// calleeSaved tracks x19–x30: the caller's state, readable on entry,
	// writable only after being saved to the frame, and restored from the
	// same absolute slot before every ret (docs/spec/94-assembler.md §7).
	calleeSaved map[int]*savedState
	// calleeSavedV tracks d8–d15: the low 64 bits of v8–v15 are the
	// caller's under AAPCS64, with the same save/restore obligation.
	calleeSavedV map[int]*savedState

	// state
	written      map[int]bool
	writtenV     map[int]bool
	writtenP     map[int]bool
	flagsValid   bool
	disp         int64 // bytes the sp has moved below entry
	dispKnown    bool
	labelDisp    map[string]int64
	pendingDisp  map[string]int64
	labels       map[string]bool
	unreachable  bool
	alignBytes   int64 // current align region stride, 0 when none
	regionInstrs int64 // instructions since the region's align directive
	alignLine    int
}

// savedState is one callee-saved register's obligation: saved at an
// absolute frame address (relative to entry sp), written since, restored
// since the last write.
type savedState struct {
	saved    bool
	slot     int64
	written  bool
	restored bool
}

func calleeSavedRegister(num int) bool { return num >= 19 && num <= 30 }

// calleeSavedVector reports v8–v15, whose d views the callee preserves.
func calleeSavedVector(num int) bool { return num >= 8 && num <= 15 }

// spanParam is a span/view parameter's contract: two consecutive general
// registers (base pointer, then the 32-bit length in the low half of the
// next register — its upper half is padding and is never consulted).
type spanParam struct {
	baseReg  int
	lenReg   int
	elem     int64
	writable bool
	// record is the exact nominal composite element type, or empty for a
	// scalar span. It is compiler-derived layout provenance, not memory
	// ownership or permission.
	record string
}

// spanFact is the live knowledge about a bound span base register. hasMin
// holds after a dominating guard `cmp wL, #N` + `b.lo <fail>`: on the
// fall-through path len >= N, so offsets below N*elem are in bounds.
type diffFact struct{ len, start int }

type subFact struct{ start, len int }

type compositeParam struct {
	reg      int
	regs     int
	size     int64
	indirect bool
}

// stackParam is a parameter placed in the caller's outgoing area.
type stackParam struct {
	name       string
	bytes      int64 // the argument's slot size there (a span 16, a reference 8, a vector 16, AAPCS64 f32 8)
	valueBytes int64 // natural value size for vector-class loads (f32 4, f64 8, vector 16)
	span       *spanParam
	comp       *compositeParam
	scalar     bool
	scalarSz   int64
	vector     bool // a vector-class parameter past v0–v7: loaded whole at valueBytes into a v register
}

type region struct {
	size     int64
	writable bool
	// source is the exact data symbol whose address formed this region.
	// It survives aliases and constant-offset narrowing.
	source string
	// record and recordOffset identify an exact tail of one nominal record
	// element. They are provenance only: they grant no extra access and say
	// nothing about ordinary memory, privacy, publication, or observers.
	record       string
	recordOffset int64
}

type spanFact struct {
	lenReg   int // the primary length register (messages)
	elem     int64
	writable bool
	// record is the exact nominal composite element type, when any. Same-
	// sized record types remain distinct across aliases and control-flow
	// meets; the name itself grants no memory authority.
	record string
	hasMin bool
	minLen int64
	// lenRegs: every w register currently holding this span's length — the
	// bound one and its copies (`mov wD, wL`). Shared between a base and its
	// copies (`mov xD, xBase`): they describe one span.
	lenRegs map[int]bool
}

// holdsLen reports whether w register n holds the span's length.
func (f *spanFact) holdsLen(n int) bool { return f.lenRegs[n] }

// boundsLen reports whether an index guarded below w register n is below
// the span's length: n holds the length, or is proven equal to a register
// that does (`cmp wA, wB; b.ne`, checker.lenEqual; Oak.Assembler
// .index_under_equal_len), or holds a constant no larger than one a
// length register holds, or is at most a shifted length by its upper
// chain (asm/bounds_arith.go; Oak.Assembler.index_under_upper).
func (c *checker) boundsLen(f *spanFact, n int) bool {
	if c.lenLike(f, n) {
		return true
	}
	root, _ := c.resolveUpper(n)
	return root != n && c.lenLike(f, root)
}

// dropLen forgets that w register n holds the length (it was written); the
// primary moves to the lowest remaining copy. A base and its copies share
// lenRegs, so the register may already be gone from the set when this fact
// is reached: the primary is settled all the same, or it would go on naming
// a register that holds something else, on whichever of the facts the walk
// met second (docs/spec/94-assembler.md §9, "The primary length register").
func (f *spanFact) dropLen(n int) {
	// The proven minimum is a fact about the span's length, which no
	// register write changes, so it is kept even when no register holds
	// the length any more: an index fact re-keyed to the span
	// (lenOfSpan) is still compared against it, and that comparison is
	// what a slack guard needs to be exact.
	delete(f.lenRegs, n)
	f.settlePrimary()
}

// lengthBeside is the register the span's length is read from once reg is
// written: the primary, or, where the primary is reg itself, the lowest of
// the others that hold the length (the primary settlePrimary then picks),
// and the primary where there is no other. Every register of lenRegs holds
// the one length, so a fact stated against any of them states it against
// the length. The slack idiom `sub wT, wL, #k` over a derived span meets
// this: the count was compared in a scratch register, the primary, and
// copied to the span's home; the scratch register is then free and is the
// one the difference is written to.
func (f *spanFact) lengthBeside(reg int) int {
	if f.lenReg != reg {
		return f.lenReg
	}
	other := -1
	for n := range f.lenRegs {
		if n != reg && (other < 0 || n < other) {
			other = n
		}
	}
	if other < 0 {
		return f.lenReg
	}
	return other
}

// settlePrimary keeps the primary a register of lenRegs: where it is one
// it stays, and otherwise it is the lowest of them, -1 for none.
func (f *spanFact) settlePrimary() {
	if f.lenRegs[f.lenReg] {
		return
	}
	f.lenReg = -1
	for reg := range f.lenRegs {
		if f.lenReg < 0 || reg < f.lenReg {
			f.lenReg = reg
		}
	}
}

// copy is the fact for a copied base register: the same span, the same
// length registers.
func (f *spanFact) copy() *spanFact {
	return &spanFact{lenReg: f.lenReg, elem: f.elem, writable: f.writable, record: f.record, hasMin: f.hasMin, minLen: f.minLen, lenRegs: f.lenRegs}
}

// cmpFact remembers a 32-bit `cmp wA, #N` or `cmp wA, wB` for exactly the
// next instruction, which must be the guarding branch: `b.lo` after
// comparing a span length with N proves len >= N; `b.hs` after comparing
// an index with N or with a length register proves index < N / index < len.
type cmpFact struct {
	valid    bool
	left     int   // the compared register
	rightReg int   // the register compared against, or -1 for an immediate
	imm      int64 // the immediate compared against
}

// ccmpFact: a conditional compare following a compare — the compare's
// fact, the condition under which the second compare replaces its flags,
// and whether the constant flags it sets otherwise have Z set.
type ccmpFact struct {
	valid bool
	guard cmpFact
	cond  string
	zSet  bool
}

// idxFact: the register is below an immediate bound (boundReg == -1) or
// below the value of another register (a span length register).
type idxFact struct {
	boundReg int
	bound    int64
	// slack: the fact is wI + bound <= len (len in boundReg) instead of
	// wI < len — the vector idiom `sub wT, wL, #K; cmp wI, wT; b.hi trap`
	// under len >= K, admitting an access of K elements at wI.
	slack bool
	// need: the minimum length under which a slack fact is exact — the K
	// of the `sub wT, wL, #K` that made the slack register, which `add wJ,
	// wI, #k` carries unchanged while it lowers bound: the subtraction
	// wrapped unless len >= K, whatever the access then reads
	// (Oak.Assembler.slack_guard). Zero for a plain fact.
	need int64
	// spanBase names the span whose length bounds this register, when
	// boundReg is lenOfSpan: the register that held the length was reused
	// after the guard, but the fact is about the span, which its base
	// register still identifies (Oak.Assembler.slack_survives_len). Zero
	// and unread otherwise, so facts stated two ways still meet.
	spanBase int
}

// lenOfSpan is the bound of an index fact whose length register is gone
// but whose span remains. The allocator reuses a length register freely
// once the guard has been taken, which cost the reads after it their
// elision until the fact could outlive the register.
const lenOfSpan = -2

// condFact: wB = 1 when `cond` held of the compare `cmp` and 0 otherwise
// (`cset wB, cond` right after the compare), so a later `cbz wB` /
// `cbnz wB` tests the compare's condition: the lowering's spelling of
// `a && b` and `a || b` (short-circuit through a boolean). Dies with a
// write to wB or to either compared register, at labels, and at calls.
type condFact struct {
	cmp  cmpFact
	cond string
}

// sumFact: the register is wI + K for the index register wI.
type sumFact struct {
	idx int
	k   int64
}

// slackFact: wT = wL - K for a span's length register wL, under len >= K.
type slackFact struct {
	len int
	k   int64
}

// spanShape recognizes span ([*]T) and view ([]T) parameter types of
// fixed-width elements, returning the element size and writability.
func spanShape(expr ast.Expression) (elem int64, writable bool, ok bool) {
	indexExpr, isIndex := expr.(*ast.IndexExpression)
	if !isIndex || indexExpr.Dot {
		return 0, false, false
	}
	marker, isMarker := indexExpr.Index.(*ast.Identifier)
	if !isMarker || (marker.Value != "*" && marker.Value != "") {
		return 0, false, false
	}
	element := indexExpr.Left
	// A span of atomic cells, `[*]Atomic[T]` (docs/spec/65-machine-memory.md
	// section 1), has the carrier's element size; the atomics address its
	// elements (atomicAccess), never a plain load or store.
	if cell, isCell := element.(*ast.IndexExpression); isCell && !cell.Dot {
		if head, isIdent := cell.Left.(*ast.Identifier); isIdent && head.Value == "Atomic" {
			element = cell.Index
		}
	}
	switch typeText(element) {
	case "u8", "i8", "byte":
		elem = 1
	case "u16", "i16":
		elem = 2
	case "u32", "i32", "rune", "f32":
		elem = 4
	case "u64", "i64", "f64":
		elem = 8
	default:
		return 0, false, false
	}
	return elem, marker.Value == "*", true
}

// spanShapeOf is spanShape extended with record elements: a span or view
// of a declared record (asm.Function.Composites) has the record's placed
// size as its element size.
func (c *checker) spanShapeOf(expr ast.Expression) (elem int64, writable bool, ok bool) {
	if elem, writable, ok = spanShape(expr); ok {
		return elem, writable, true
	}
	indexExpr, isIndex := expr.(*ast.IndexExpression)
	if !isIndex || indexExpr.Dot {
		return 0, false, false
	}
	marker, isMarker := indexExpr.Index.(*ast.Identifier)
	if !isMarker || (marker.Value != "*" && marker.Value != "") {
		return 0, false, false
	}
	comp, isComposite := c.fn.Composites[typeText(indexExpr.Left)]
	if !isComposite || comp.Size <= 0 {
		return 0, false, false
	}
	return comp.Size, marker.Value == "*", true
}

// recordSpanName returns the exact nominal composite element type of a span
// or view. The compiler-supplied composite table, the source type, and the
// classified ABI stride must all agree; an empty result carries no nominal
// provenance. This is never memory-access authority.
func recordSpanName(comps map[string]Composite, expr ast.Expression, elem int64) string {
	indexExpr, isIndex := expr.(*ast.IndexExpression)
	if !isIndex || indexExpr.Dot {
		return ""
	}
	marker, isMarker := indexExpr.Index.(*ast.Identifier)
	if !isMarker || (marker.Value != "*" && marker.Value != "") {
		return ""
	}
	name := typeText(indexExpr.Left)
	comp, known := comps[name]
	if !known || comp.Size <= 0 || comp.Size != elem {
		return ""
	}
	return name
}

func (c *checker) errorf(line int, format string, args ...interface{}) {
	c.errors = append(c.errors, fmt.Sprintf("%s:%d: %s", c.fn.Name, line, fmt.Sprintf(format, args...)))
}

// --- signature ---------------------------------------------------------

func typeText(expr ast.Expression) string {
	if expr == nil {
		return "()"
	}
	return expr.String()
}

func (c *checker) checkSignature(decl *ast.FunctionStatement) {
	sig := c.fn.Signature
	if decl == nil {
		c.errorf(c.fn.Line, "no Oak declaration named %s for this asm function", c.fn.Name)
		return
	}
	if len(sig.Parameters) != len(decl.Parameters) {
		c.errorf(c.fn.Line, "signature mismatch: asm unit declares %d parameters, Oak declares %d", len(sig.Parameters), len(decl.Parameters))
		return
	}
	for i, param := range sig.Parameters {
		other := decl.Parameters[i]
		if param.Name.Value != other.Name.Value || typeText(param.Type) != typeText(other.Type) || param.Variadic != other.Variadic {
			c.errorf(c.fn.Line, "signature mismatch at parameter %d: asm unit has %s: %s, Oak declaration has %s: %s",
				i+1, param.Name.Value, typeText(param.Type), other.Name.Value, typeText(other.Type))
			return
		}
	}
	if typeText(sig.ReturnType) != typeText(decl.ReturnType) {
		c.errorf(c.fn.Line, "signature mismatch: asm unit returns %s, Oak declaration returns %s", typeText(sig.ReturnType), typeText(decl.ReturnType))
	}
}

// contractClass maps a boundary type to its register class; v1 admits the
// fixed-width integers, Bool, and simd vectors.
func contractClass(expr ast.Expression) (RegClass, bool) {
	switch typeText(expr) {
	case "u8", "u16", "u32", "i8", "i16", "i32", "Bool", "byte", "rune":
		return ClassW, true
	case "u64", "i64":
		return ClassX, true
	case "f32", "f64":
		return ClassV, true // AAPCS64: floating-point values travel in v0–v7 (s/d views)
	}
	if strings.HasPrefix(typeText(expr), "simd.") {
		return ClassV, true
	}
	return 0, false
}

// floatView is the scalar view a floating-point parameter or result binds
// as: "s" for f32, "d" for f64, "" for a simd vector.
func floatView(expr ast.Expression) string {
	switch typeText(expr) {
	case "f32":
		return "s"
	case "f64":
		return "d"
	}
	return ""
}

// bindContract assigns AAPCS64 contract registers (x0..x7 / v0..v7) and
// verifies every parameter is bound explicitly at its class.
func (c *checker) bindContract() {
	c.paramClass = map[string]RegClass{}
	c.paramRegister = map[string]int{}
	c.paramView = map[string]string{}
	c.bound = map[int]bool{}
	c.spans = map[int]*spanFact{}
	c.idxFacts = map[int]idxFact{}
	c.slackFacts = map[int]slackFact{}
	c.condFacts = map[int]condFact{}
	c.slotIdx = map[int64]idxFact{}
	c.loadedFrom = map[int]int64{}
	c.spanParams = map[string]spanParam{}
	c.compositeParams = map[string]compositeParam{}
	c.regions = map[int]region{}
	c.globalPages = map[int]string{}
	c.globalAddrs = map[int]string{}
	c.lenEqual = map[int]int{}
	c.sumFacts = map[int]sumFact{}
	c.upper = map[int]upperFact{}
	c.mid = map[int]midFact{}
	c.resultRegs = 1
	c.stackParams = map[int64]stackParam{}
	c.stackSpanFacts = map[string][]*spanFact{}
	// The integer-class parameters in order, laid out by the shared rule
	// (asm/abi.go): registers while they fit, then the stack.
	type intParam struct {
		param    *ast.FunctionParameter
		class    ArgClass
		span     *spanParam
		comp     *compositeParam
		scalarSz int64
	}
	var ints []intParam
	nextVector := 0
	// The classification is the shared one (asm/abi.go classifyArguments):
	// the backend places arguments by it and the call summary reads them
	// by it, so the three never disagree.
	for _, arg := range classifyArguments(c.fn.Signature.Parameters, c.fn.Composites) {
		param := arg.param
		if arg.problem != "" {
			c.errorf(c.fn.Line, "%s", arg.problem)
			continue
		}
		switch arg.kind {
		case argRecord:
			c.paramClass[param.Name.Value] = ClassX
			ints = append(ints, intParam{param: param, class: arg.class, comp: &compositeParam{regs: arg.class.Words, size: arg.comp.Size, indirect: arg.indirect}})
		case argSpan:
			c.paramClass[param.Name.Value] = ClassX
			ints = append(ints, intParam{param: param, class: arg.class, span: &spanParam{elem: arg.elem, writable: arg.writable, record: recordSpanName(c.fn.Composites, param.Type, arg.elem)}})
		case argVector:
			c.paramClass[param.Name.Value] = ClassV
			c.paramView[param.Name.Value] = floatView(param.Type)
			if c.fn.Arch == ArchRV64 {
				if nextVector > 7 {
					c.errorf(c.fn.Line, "more than eight vector parameters exceed the register contract")
					continue
				}
				c.paramRegister[param.Name.Value] = nextVector
				nextVector++
				continue
			}
			// AArch64: the vector class shares the layout — v0–v7 while they
			// fit, then the caller's outgoing area (a 128-bit vector sixteen
			// bytes, sixteen-aligned), read whole by a q load.
			ints = append(ints, intParam{param: param, class: arg.class})
		default:
			class, _ := contractClass(param.Type)
			c.paramClass[param.Name.Value] = class
			c.paramView[param.Name.Value] = floatView(param.Type)
			ints = append(ints, intParam{param: param, class: arg.class, scalarSz: arg.scalarSz})
		}
	}
	classes := make([]ArgClass, len(ints))
	for i, ip := range ints {
		classes[i] = ip.class
	}
	places, stackBytes := LayoutArguments(classes, c.fn.PackedStackArgs)
	c.stackArgs = stackBytes
	for i, ip := range ints {
		name := ip.param.Name.Value
		place := places[i]
		if place.OnStack {
			c.paramRegister[name] = -1
			sp := stackParam{name: name, bytes: stackSize(c.fn.PackedStackArgs, ip.class), valueBytes: ip.class.Bytes, scalarSz: ip.scalarSz}
			switch {
			case ip.class.Vector:
				sp.vector = true
			case ip.span != nil:
				sp.span = ip.span
			case ip.comp != nil:
				sp.comp = ip.comp
			default:
				sp.scalar = true
			}
			c.stackParams[place.Offset] = sp
			continue
		}
		c.paramRegister[name] = place.Reg
		switch {
		case ip.span != nil:
			ip.span.baseReg, ip.span.lenReg = place.Reg, place.Reg+1
			c.spanParams[name] = *ip.span
		case ip.comp != nil:
			ip.comp.reg = place.Reg
			c.compositeParams[name] = *ip.comp
		}
	}

	ret := typeText(c.fn.Signature.ReturnType)
	switch ret {
	case "()":
		c.hasResult = false
	case "never":
		c.never = true
	default:
		if comp, isComposite := c.fn.Composites[ret]; isComposite {
			switch {
			case comp.OverAligned:
				c.errorf(c.fn.Line, "return type %s is an over-aligned record requiring the platform aggregate ABI", ret)
			case comp.HFA:
				c.errorf(c.fn.Line, "return type %s is a homogeneous floating-point aggregate (v registers); v1 leaves it to the C backend", ret)
			case comp.Size > 16:
				// The caller passes the result area in x8; the body stores
				// into it (a writable region of the record's size).
				c.resultIndirect = true
			default:
				c.hasResult = true
				c.resultClass = ClassX
				c.resultRegs = int((comp.Size + 7) / 8)
			}
			break
		}
		class, ok := contractClass(c.fn.Signature.ReturnType)
		if !ok {
			c.errorf(c.fn.Line, "return type %s cannot cross the asm boundary in v1", ret)
		}
		c.hasResult = true
		c.resultClass = class
	}

	seen := map[string]bool{}
	for _, binding := range c.fn.Bindings {
		class, isParam := c.paramClass[binding.Param]
		if !isParam {
			c.errorf(binding.Line, "bind: %s is not a parameter of %s", binding.Param, c.fn.Name)
			continue
		}
		if seen[binding.Param] {
			c.errorf(binding.Line, "bind: parameter %s bound twice", binding.Param)
			continue
		}
		seen[binding.Param] = true
		want := c.paramRegister[binding.Param]
		if want < 0 || binding.OnStack {
			// A parameter beyond the register contract: the binding names
			// the entry-relative offset the layout assigned it.
			sp, at := c.stackParams[binding.Stack]
			if !binding.OnStack || !at || sp.name != binding.Param {
				c.errorf(binding.Line, "bind: parameter %s arrives on the stack at entry sp + %d (the register contract is exhausted)", binding.Param, c.stackOffsetOf(binding.Param))
			}
			continue
		}
		if span, isSpan := c.spanParams[binding.Param]; isSpan {
			if binding.Length == nil {
				c.errorf(binding.Line, "bind: span parameter %s binds a pair: bind x%d, w%d = %s (base pointer, 32-bit length)", binding.Param, span.baseReg, span.lenReg, binding.Param)
				continue
			}
			if binding.Register.Class != ClassX || binding.Register.Num != span.baseReg ||
				binding.Length.Class != ClassW || binding.Length.Num != span.lenReg {
				c.errorf(binding.Line, "bind: span parameter %s arrives as x%d (base), w%d (length; the upper half of x%d is padding), not %s, %s", binding.Param, span.baseReg, span.lenReg, span.lenReg, binding.Register.Text, binding.Length.Text)
				continue
			}
			c.bound[span.baseReg] = true
			c.bound[span.lenReg] = true
			c.spans[span.baseReg] = &spanFact{lenReg: span.lenReg, elem: span.elem, writable: span.writable, record: span.record, lenRegs: map[int]bool{span.lenReg: true}}
			continue
		}
		if comp, isComposite := c.compositeParams[binding.Param]; isComposite {
			if binding.Register.Class != ClassX || binding.Register.Num != comp.reg {
				c.errorf(binding.Line, "bind: record parameter %s arrives in x%d, not %s", binding.Param, comp.reg, binding.Register.Text)
				continue
			}
			switch {
			case comp.regs == 2 && (binding.Length == nil || binding.Length.Class != ClassX || binding.Length.Num != comp.reg+1):
				c.errorf(binding.Line, "bind: record parameter %s (%d bytes) arrives as two chunks: bind x%d, x%d = %s", binding.Param, comp.size, comp.reg, comp.reg+1, binding.Param)
				continue
			case comp.regs == 1 && binding.Length != nil:
				if comp.indirect {
					c.errorf(binding.Line, "bind: record parameter %s (%d bytes) arrives by reference in x%d alone", binding.Param, comp.size, comp.reg)
				} else {
					c.errorf(binding.Line, "bind: record parameter %s (%d bytes) arrives in x%d alone", binding.Param, comp.size, comp.reg)
				}
				continue
			}
			for i := 0; i < comp.regs; i++ {
				c.bound[comp.reg+i] = true
			}
			if comp.indirect {
				c.regions[comp.reg] = region{size: comp.size}
			}
			continue
		}
		if binding.Length != nil {
			c.errorf(binding.Line, "bind: parameter %s is a scalar and binds one register", binding.Param)
			continue
		}
		if view := c.paramView[binding.Param]; view != "" && binding.Register.Vec != view {
			c.errorf(binding.Line, "bind: floating-point parameter %s arrives in %s%d, not %s", binding.Param, view, want, binding.Register.Text)
			continue
		}
		if binding.Register.Class != class || binding.Register.Num != want {
			c.errorf(binding.Line, "bind: parameter %s arrives in %s%d (%s), not %s", binding.Param, classPrefix(class), want, class, binding.Register.Text)
			continue
		}
		c.bound[binding.Register.Num] = true
	}
	for _, param := range c.fn.Signature.Parameters {
		if _, isParam := c.paramClass[param.Name.Value]; isParam && !seen[param.Name.Value] {
			c.errorf(c.fn.Line, "parameter %s is never bound: bindings are written, not inferred (bind %s%d = %s)", param.Name.Value, classPrefix(c.paramClass[param.Name.Value]), c.paramRegister[param.Name.Value], param.Name.Value)
		}
	}
}

// stackOffsetOf is the entry-relative offset of a stack parameter (-1 when
// the parameter is not one), for messages.
func (c *checker) stackOffsetOf(name string) int64 {
	for off, sp := range c.stackParams {
		if sp.name == name {
			return off
		}
	}
	return -1
}

// incomingRead admits a load from the incoming stack-argument area — an
// entry-relative address at or above the entry sp, inside the area the
// layout assigned — and binds what it reads: a stack span's base word
// makes the destination a span base (its length register joins when the
// length word is loaded), a by-reference record's word a read-only
// region; a scalar's or a chunk's word is a value. Reports whether the
// access was one.
func (c *checker) incomingRead(instr Instruction, mem Memory, regs []Register, size int64, isStore bool) bool {
	if !c.dispKnown || mem.Index != nil || mem.Mode != MemOffset || len(regs) != 1 {
		return false
	}
	addr := -c.disp + mem.Offset
	if addr < 0 {
		return false
	}
	if isStore {
		c.errorf(instr.Line, "%s writes the caller's argument area at entry sp + %d", instr.Mnemonic, addr)
		return true
	}
	if addr+size > c.stackArgs {
		c.errorf(instr.Line, "%s reads entry sp + %d, past the %d-byte incoming argument area", instr.Mnemonic, addr, c.stackArgs)
		return true
	}
	dest := regs[0]
	for off, sp := range c.stackParams {
		if addr < off || addr+size > off+sp.bytes {
			continue
		}
		if sp.vector {
			// A vector-class parameter past v0–v7: its value bytes (4 for f32,
			// 8 for f64, 16 for a 128-bit vector) load whole from the start of
			// its stack slot into a vector/FP register (`ldr sN`/`dN`/`qN`).
			wantSize := sp.valueBytes
			if wantSize <= 0 {
				wantSize = sp.bytes
			}
			if dest.Class != ClassV || addr != off || size != wantSize {
				c.errorf(instr.Line, "%s reads the vector parameter %s other than whole into a vector register", instr.Mnemonic, sp.name)
				return true
			}
			c.write(instr, dest)
			return true
		}
		if dest.Class != ClassW && dest.Class != ClassX {
			c.errorf(instr.Line, "%s: an incoming argument loads into a general register", instr.Mnemonic)
			return true
		}
		c.write(instr, dest)
		switch {
		case sp.span != nil && addr == off && size == 8:
			fact := &spanFact{lenReg: -1, elem: sp.span.elem, writable: sp.span.writable, record: sp.span.record, lenRegs: map[int]bool{}}
			c.spans[dest.Num] = fact
			c.stackSpanFacts[sp.name] = append(c.stackSpanFacts[sp.name], fact)
		case sp.span != nil && addr == off+8 && size == 4:
			for _, fact := range c.stackSpanFacts[sp.name] {
				fact.lenRegs[dest.Num] = true
				if fact.lenReg < 0 {
					fact.lenReg = dest.Num
				}
			}
		case sp.span != nil:
			c.errorf(instr.Line, "%s reads the span parameter %s at an offset that is neither its base nor its length", instr.Mnemonic, sp.name)
		case sp.comp != nil && sp.comp.indirect && addr == off && size == 8:
			c.regions[dest.Num] = region{size: sp.comp.size}
		}
		return true
	}
	c.errorf(instr.Line, "%s reads entry sp + %d, which no stack parameter covers", instr.Mnemonic, addr)
	return true
}

func classPrefix(class RegClass) string {
	switch class {
	case ClassW:
		return "w"
	case ClassV:
		return "v"
	}
	return "x"
}

func (c *checker) declareClobbers() {
	c.clobbered = map[int]bool{}
	c.clobberV = map[int]bool{}
	c.clobberP = map[int]bool{}
	for _, reg := range c.fn.Clobbers {
		switch reg.Class {
		case ClassSP:
			c.errorf(c.fn.Line, "clobber: sp is never a clobber; declare a frame")
		case ClassV, ClassZ:
			c.clobberV[reg.Num] = true // zN is vN with its scalable upper part
		case ClassP, ClassPN:
			c.clobberP[reg.Num] = true
		case ClassZA, ClassZT:
			c.errorf(c.fn.Line, "clobber: the ZA array is enabled by smstart, not clobbered")
		default:
			if reg.ZeroRegister() {
				c.errorf(c.fn.Line, "clobber: the zero register cannot be clobbered")
				continue
			}
			c.clobbered[reg.Num] = true
		}
	}
}

// --- the walk ----------------------------------------------------------

func (c *checker) walk() {
	c.written = map[int]bool{}
	c.writtenV = map[int]bool{}
	c.writtenP = map[int]bool{}
	if c.resultIndirect {
		// x8 addresses the caller's result area on entry.
		c.written[8] = true
		c.regions[8] = region{size: c.fn.Composites[typeText(c.fn.Signature.ReturnType)].Size, writable: true}
	}
	c.frameAddrs = map[int]int64{}
	c.leFacts = map[int]int{}
	c.diffFacts = map[int]diffFact{}
	c.subFacts = map[int]subFact{}
	c.constFacts = map[int]int64{}
	c.labelDisp = map[string]int64{}
	c.pendingDisp = map[string]int64{}
	c.labels = map[string]bool{}
	c.dispKnown = true
	c.calleeSaved = map[int]*savedState{}
	for num := 19; num <= 30; num++ {
		c.calleeSaved[num] = &savedState{}
	}
	c.calleeSavedV = map[int]*savedState{}
	for num := 8; num <= 15; num++ {
		c.calleeSavedV[num] = &savedState{}
	}

	// Labels are known up front so forward branches resolve.
	for _, item := range c.fn.Items {
		if label, ok := item.(Label); ok {
			if c.labels[label.Name] {
				c.errorf(label.Line, "duplicate label %s", label.Name)
			}
			c.labels[label.Name] = true
		}
	}

	terminated := false
	for _, item := range c.fn.Items {
		switch it := item.(type) {
		case Label:
			c.enterLabel(it)
			terminated = false
		case Align:
			// An aligned region is an entry point the hardware (or a
			// vector-table dispatch) may reach directly: control starts
			// fresh there — sp at displacement 0, flags unknown. Falling
			// INTO an entry with a live frame is refused.
			c.closeRegion(it.Line)
			if !c.unreachable && c.dispKnown && c.disp != 0 && c.regionInstrs > 0 {
				c.errorf(it.Line, "fall-through into an aligned entry with sp displacement %d: release the frame or end the previous region", c.disp)
			}
			c.alignBytes = it.Bytes
			c.regionInstrs = 0
			c.alignLine = it.Line
			c.unreachable = false
			c.disp = 0
			c.dispKnown = true
			c.flagsValid = false
			terminated = false
		case Instruction:
			if c.contextDead {
				// Block versioning: a branch this context decides left
				// this region unreachable, so its items are not checked
				// (the meet pass checks them under the meet, and the other
				// contexts under theirs).
				continue
			}
			if c.unreachable {
				c.errorf(it.Line, "unreachable instruction after an unconditional transfer; start a label")
				c.unreachable = false
			}
			c.regionInstrs++
			terminated = c.instruction(it)
		}
	}
	c.closeRegion(0)
	if !terminated && !c.contextDead {
		c.errorf(c.fn.Line, "control falls off the end of %s: end with ret, b, or eret", c.fn.Name)
	}
	for name := range c.pendingDisp {
		if !c.labels[name] {
			c.errorf(c.fn.Line, "branch to undefined label %s", name)
		}
	}
}

func (c *checker) closeRegion(line int) {
	if c.alignBytes == 0 {
		return
	}
	if c.regionInstrs*4 > c.alignBytes {
		c.errorf(c.alignLine, "align %d region holds %d instructions (%d bytes), exceeding its %d-byte stride", c.alignBytes, c.regionInstrs, c.regionInstrs*4, c.alignBytes)
	}
}

func (c *checker) enterLabel(label Label) {
	// A label and a call target share the object's name space, and the
	// encoder resolves a name to a label of the body before a symbol
	// (asm/encode.go): a label spelled as an Oak-visible function would
	// turn `bl f` into a jump inside this body, while this checker and
	// the verifier read it as the call. Such a body is refused
	// (docs/spec/94-assembler.md, "Labels and call targets").
	if c.symbols[label.Name] && label.Name != c.fn.Name && ast.BuiltinShadowName(label.Name) != c.fn.Name {
		c.errorf(label.Line, "label %s has the name of an Oak-visible function: a branch or call to it would not reach the function", label.Name)
	}
	// A label merges control: its sp displacement must agree with every
	// branch that targets it, and flags are conservatively unknown.
	if !c.unreachable {
		c.arrive(label.Name) // the fall-through predecessor
	}
	if expected, pending := c.pendingDisp[label.Name]; pending {
		if c.dispKnown && !c.unreachable && expected != c.disp {
			c.errorf(label.Line, "label %s reached with sp displacement %d by fall-through and %d by branch", label.Name, c.disp, expected)
		}
		c.disp = expected
		c.dispKnown = true
	} else if c.unreachable || !c.dispKnown {
		c.errorf(label.Line, "label %s has no known stack displacement: it is only reachable by a later branch", label.Name)
		c.dispKnown = true
		c.disp = 0
	}
	c.labelDisp[label.Name] = c.disp
	// Flags at the label: the fixpoint's assumption, as the guard facts
	// below — valid only when every predecessor arrives with flags a
	// producer set; the first pass carries the fall-through's over (a
	// label reached by branches alone starts with none), the conservative
	// fallback knows none.
	if c.unreachable || c.forgetAtLabels {
		c.flagsValid = false
	}
	c.unreachable = false
	// Guard facts at the label: the fixpoint's assumption for it — the meet
	// of every predecessor's facts — or, on the first pass (no assumption
	// yet) the optimistic carry-over, or under the conservative fallback
	// nothing at all.
	c.contextDead = false
	switch {
	case c.pinnedState != nil && label.Name == c.pinnedLabel:
		// Block versioning: this pass enters the label with one of the
		// states that reach it, not the meet of them all.
		c.forgetGuards()
		c.applyGuards(c.pinnedState)
	case c.forgetAtLabels:
		c.forgetGuards()
	case c.labelIn == nil:
		// The first pass has no assumption from a previous iteration, so
		// it starts the label at the meet of the predecessors already
		// walked — the branches that target it and the fall-through,
		// which arrive above has just recorded. Carrying the textual
		// state over instead starts a label pessimistically whenever the
		// instructions before it belong to a path that does not reach it,
		// and a loop then locks that in: the meet only ever shrinks, so a
		// fact lost on the first pass is lost for good, however many
		// passes follow (docs/spec/94-assembler.md §9.ao).
		if seen, known := c.labelArrive[label.Name]; known {
			c.applyGuards(seen)
		}
		c.pendingCmp = cmpFact{}
		c.pendingCcmp = ccmpFact{}
		c.condFacts = map[int]condFact{}
	default:
		if assumed, known := c.labelIn[label.Name]; known {
			c.applyGuards(assumed)
		} else {
			c.forgetGuards() // no predecessor reached it: unreachable label
			c.flagsValid = false
		}
	}
}

// guardFacts reads what the fall-through of a conditional branch on the
// compare `guard` proves when the branch condition is `cond` — the branch
// leaves on `cond`, so the path after it has its negation. The same
// reading serves `b.cond` itself and a condition materialized by `cset`
// and tested by `cbz`/`cbnz` (condFacts, Oak.Assembler.cset_cbz).
// conditionInverse pairs each condition code with its complement: the
// taken path of `b.cond` is the fall-through of `b.inverse`.
var conditionInverse = map[string]string{
	"eq": "ne", "ne": "eq", "hs": "lo", "cs": "cc", "lo": "hs", "cc": "cs", "mi": "pl", "pl": "mi",
	"vs": "vc", "vc": "vs", "hi": "ls", "ls": "hi", "ge": "lt", "lt": "ge", "gt": "le", "le": "gt",
}

func (c *checker) guardFacts(guard cmpFact, cond string) {
	// `cmp wL, #N` then `b.lo fail`: the fall-through path knows
	// len >= N for every span whose length register is wL — or is proven
	// equal to wL (`cmp wA, wB; b.ne`, lenEqual): equal lengths share
	// their minimum (Oak.Assembler.index_under_equal_len's premise), so
	// `len(a) == len(b) ? { … }` lets one span's slack test stand for
	// both, as it does for the element guards.
	if guard.valid && guard.rightReg < 0 && (cond == "lo" || cond == "cc") {
		for _, fact := range c.spans {
			if c.measuresLen(fact, guard.left) {
				fact.hasMin = true
				fact.minLen = guard.imm
			}
		}
	}
	// `cmp wL, #K` then `b.ne fail`: the fall-through path has len == K, so
	// len >= K (Oak.Extents.exact_length_min) — `assert(len(v) == u32(K))`
	// and `len(v) == u32(K) ? …` as the lowering spells them.
	if guard.valid && guard.rightReg < 0 && cond == "ne" && guard.imm >= 0 {
		for _, fact := range c.spans {
			if c.measuresLen(fact, guard.left) && (!fact.hasMin || fact.minLen < guard.imm) {
				fact.hasMin = true
				fact.minLen = guard.imm
			}
		}
	}
	// `cmp wI, wL` / `cmp wI, #K` then `b.hs exit`: the fall-through
	// path knows wI < len / wI < K — the index guard of a loop walking
	// a span (Oak.Assembler.index_access).
	if guard.valid && (cond == "hs" || cond == "cs") {
		if slack, isSlack := c.slackFacts[guard.rightReg]; isSlack {
			// `sub wT, wL, #K` then `cmp wI, wT` then `b.hs trap`: the
			// exclusive form of the slack guard, wI < len - K, which
			// under len >= K gives wI + K <= len as well
			// (Oak.Assembler.slack_guard_strict) — the wrap-free
			// remaining guard `i < len(v) - K` before reads at i + k, k < K.
			c.recordIdxFact(guard.left, idxFact{boundReg: slack.len, bound: slack.k, slack: true, need: slack.k})
		} else {
			c.recordIdxFact(guard.left, idxFact{boundReg: guard.rightReg, bound: guard.imm})
		}
	}
	// `sub wT, wL, #K` then `cmp wI, wT` then `b.hi trap`: the
	// fall-through path knows wI + K <= len — the guard of a K-element
	// vector access at wI (Oak.Assembler.index_access, K lanes).
	if guard.valid && guard.rightReg >= 0 && cond == "hi" {
		if slack, isSlack := c.slackFacts[guard.rightReg]; isSlack {
			c.recordIdxFact(guard.left, idxFact{boundReg: slack.len, bound: slack.k, slack: true, need: slack.k})
		}
	}
	// `cmp wS, wL` then `b.hi trap`: the fall-through path knows
	// wS <= wL; against a difference register wT = wL - wS this is the
	// subslice count bound wN <= wL - wS.
	if guard.valid && guard.rightReg >= 0 && cond == "hi" {
		c.leFacts[guard.left] = guard.rightReg
		if diff, isDiff := c.diffFacts[guard.rightReg]; isDiff {
			c.subFacts[guard.left] = subFact{start: diff.start, len: diff.len}
		}
	}
	// `add wS, wI, #K` then `cmp wL, wS` then `b.lo exit` over a span's
	// length wL: the fall-through path knows len >= wI + K — the guard
	// `len(v) >= i + K` as the generator spells it — the slack fact under
	// which wI's element and the K - 1 after it are inside the span
	// (Oak.Assembler.sum_guard_slack); no subtraction made it, so it needs
	// no minimum length. Symmetric: `cmp wS, wL` then `b.hi exit`.
	if guard.valid && guard.rightReg >= 0 {
		lenReg, sumReg := -1, -1
		switch {
		case cond == "lo" || cond == "cc":
			lenReg, sumReg = guard.left, guard.rightReg
		case cond == "hi":
			lenReg, sumReg = guard.rightReg, guard.left
		}
		if lenReg >= 0 {
			if sum, isSum := c.sumFacts[sumReg]; isSum {
				for _, fact := range c.spans {
					if fact.holdsLen(lenReg) {
						c.idxFacts[sum.idx] = idxFact{boundReg: lenReg, bound: sum.k, slack: true}
						break
					}
				}
			}
		}
	}
	// `cmp wA, wB` then `b.ne exit`: the fall-through path knows the two
	// registers are equal — two spans' lengths, so an index guarded below
	// one is below the other (Oak.Assembler.index_under_equal_len).
	if guard.valid && guard.rightReg >= 0 && cond == "ne" && guard.left != guard.rightReg {
		c.recordLenEqual(guard.left, guard.rightReg)
	}
}

// recordLenEqual records that w registers a and b hold one value. The map
// keeps one partner per register, so a register already paired keeps its
// pair — `len(dst) == len(a) && len(b) == len(a)` leaves a paired with
// dst and b pointing at a — and equalLenReg reads the pairs as a graph,
// in both directions, so every register the compares chained is reached.
func (c *checker) recordLenEqual(a, b int) {
	if c.lenEqual == nil {
		c.lenEqual = map[int]int{}
	}
	if _, paired := c.lenEqual[a]; !paired {
		c.lenEqual[a] = b
	}
	if _, paired := c.lenEqual[b]; !paired {
		c.lenEqual[b] = a
	}
}

// measuresLen reports whether w register n holds the span's length or is
// proven equal to a register that does (checker.lenEqual).
func (c *checker) measuresLen(f *spanFact, n int) bool {
	return f.holdsLen(n) || c.equalLenReg(f, n) >= 0
}

// equalLenReg returns a register holding span f's length that `cmp wA,
// wB; b.ne` proved equal (lenEqual) to w register n — through the chain
// of compares in either direction, and through the other registers
// holding the same length as any register on it (a span's copies of its
// length are one value, and a compare may have read the copy where a
// slack fact names the primary) — or -1.
func (c *checker) equalLenReg(f *spanFact, n int) int {
	if len(c.lenEqual) == 0 {
		return -1
	}
	reached := map[int]bool{n: true}
	queue := []int{n}
	for len(queue) > 0 {
		r := queue[0]
		queue = queue[1:]
		var next []int
		if other, equal := c.lenEqual[r]; equal {
			next = append(next, other)
		}
		for key, value := range c.lenEqual {
			if value == r {
				next = append(next, key)
			}
		}
		for _, g := range c.spans {
			if g != f && g.holdsLen(r) {
				for alias := range g.lenRegs {
					next = append(next, alias)
				}
			}
		}
		for _, m := range next {
			if !reached[m] {
				reached[m] = true
				queue = append(queue, m)
			}
		}
	}
	best := -1
	for r := range reached {
		if r != n && f.holdsLen(r) && (best < 0 || r < best) {
			best = r
		}
	}
	return best
}

// forgetGuards drops every span length guard: control merged (label) or
// left the function (call), so no fall-through fact survives.
func (c *checker) forgetGuards() {
	for _, fact := range c.spans {
		fact.hasMin = false
	}
	c.pendingCmp = cmpFact{}
	c.pendingCcmp = ccmpFact{}
	c.idxFacts = map[int]idxFact{}
	c.slackFacts = map[int]slackFact{}
	c.condFacts = map[int]condFact{}
	c.slotIdx = map[int64]idxFact{}
	c.loadedFrom = map[int]int64{}
	c.frameAddrs = map[int]int64{}
	c.globalPages = map[int]string{}
	c.globalAddrs = map[int]string{}
	c.leFacts = map[int]int{}
	c.diffFacts = map[int]diffFact{}
	c.subFacts = map[int]subFact{}
	c.constFacts = map[int]int64{}
	c.lenEqual = map[int]int{}
	c.sumFacts = map[int]sumFact{}
	c.upper = map[int]upperFact{}
	c.mid = map[int]midFact{}
}

// instruction checks one instruction and reports whether it ends control.
func (c *checker) instruction(instr Instruction) bool {
	// A length comparison guards exactly the next instruction.
	guard := c.pendingCmp
	c.pendingCmp = cmpFact{}
	ccmpGuard := c.pendingCcmp
	c.pendingCcmp = ccmpFact{}
	if instr.Mnemonic == "ccmp" && guard.valid && len(instr.Operands) == 4 {
		// The compare's fact rides through the conditional compare to
		// the branch after it (the `b.` case below).
		if cond, isCond := instr.Operands[3].(Condition); isCond {
			if nzcv, isImm := instr.Operands[2].(Immediate); isImm {
				c.pendingCcmp = ccmpFact{valid: true, guard: guard, cond: cond.Code, zSet: nzcv.Value&4 != 0}
			}
		}
	}
	spec := instructionTable[instr.Mnemonic]
	if spec.tableForms && (len(spec.forms) == 0 || usesScalable(instr.Operands)) {
		return c.scalable(instr) // SVE/SME: Arm's templates are the forms (asm/isa_sme.go)
	}
	matched, ok := matchForm(spec, instr.Operands)
	if !ok {
		c.errorf(instr.Line, "%s: operands %s do not match any legal form (width discipline: X with X, W with W)", instr.Mnemonic, describeOperands(instr.Operands))
		return false
	}
	if spec.system && !c.fn.System {
		c.errorf(instr.Line, "%s requires the unit's `system` capability", instr.Mnemonic)
	}
	if c.sm {
		// Most Advanced SIMD is illegal in streaming mode; the encoding
		// table carries Arm's per-encoding rule.
		if _, _, e, err := encodeInstruction(instr, 0, map[string]int64{}); err == nil && e != nil {
			c.requireMode(instr, e.enc.Mode)
		}
	}
	for _, operand := range instr.Operands {
		switch operand.(type) {
		case Shifted, Extended:
			if !modifierAllowed(instr.Mnemonic, operand) {
				c.errorf(instr.Line, "%s takes no shifted or extended register operand", instr.Mnemonic)
			}
		}
	}
	if finding := vectorDiscipline(instr); finding != "" {
		c.errorf(instr.Line, "%s: %s", instr.Mnemonic, finding)
	}
	if imm, isImm := lastImmediate(instr.Operands); isImm && imm.Shift != 0 {
		vectorDest := false
		if reg, isReg := instr.Operands[0].(Register); isReg && reg.Class == ClassV {
			vectorDest = true // movi/mvni/orr/bic vector immediates take `lsl #n`
		}
		switch instr.Mnemonic {
		case "movz", "movk", "movn":
			if imm.Shift%16 != 0 || imm.Shift > 48 || imm.MSL {
				c.errorf(instr.Line, "%s: the immediate shift must be lsl #0, #16, #32, or #48", instr.Mnemonic)
			}
		case "add", "adds", "sub", "subs", "cmp", "cmn":
			if imm.Shift != 12 || imm.MSL {
				c.errorf(instr.Line, "%s: an immediate is shifted by lsl #12 or not at all", instr.Mnemonic)
			}
		default:
			if !vectorDest {
				c.errorf(instr.Line, "%s takes no shifted immediate", instr.Mnemonic)
			}
		}
	}

	switch instr.Mnemonic {
	case "b":
		return c.branch(instr, true)
	case "b.":
		// A64 AL and NV both branch unconditionally without consuming NZCV.
		if instr.Cond == "al" || instr.Cond == "nv" {
			return c.branch(instr, true)
		}
		if !c.flagsValid {
			c.errorf(instr.Line, "b.%s consumes flags no dominating instruction produced (cmp/adds/subs must precede it with no intervening label or call)", instr.Cond)
		}
		if !guard.valid && ccmpGuard.valid && (instr.Cond == "eq" || instr.Cond == "ne") {
			// `cmp wI, wL; ccmp wR, #k, #nzcv, c; b.eq/b.ne target`
			// (machine.FuseExits): where c fails the constant flags decide
			// the branch alone. When they fail it (`b.eq` with Z clear,
			// `b.ne` with Z set — a loop's back edge), the branch is taken
			// only where c held and the second compare agreed, so the
			// taken path knows the first compare's fact under c, as `b.c
			// target`'s would, and the fall-through knows nothing. When
			// they take it (`b.ne` with Z clear, `b.eq` with Z set — a
			// loop's entry exit), the fall-through is reached only where c
			// held and the second compare failed, so it knows the fact,
			// and the taken path knows nothing.
			inverse, known := conditionInverse[ccmpGuard.cond]
			if known {
				takenKnows := (instr.Cond == "eq" && !ccmpGuard.zSet) || (instr.Cond == "ne" && ccmpGuard.zSet)
				if takenKnows {
					savedIdx := map[int]idxFact{}
					for reg, fact := range c.idxFacts {
						savedIdx[reg] = fact
					}
					savedMins := map[*spanFact][2]int64{}
					for _, fact := range c.spans {
						has := int64(0)
						if fact.hasMin {
							has = 1
						}
						savedMins[fact] = [2]int64{has, fact.minLen}
					}
					c.guardFacts(ccmpGuard.guard, inverse)
					c.branch(instr, false)
					c.idxFacts = savedIdx
					for fact, saved := range savedMins {
						fact.hasMin, fact.minLen = saved[0] != 0, saved[1]
					}
					return false
				}
				c.branch(instr, false)
				c.guardFacts(ccmpGuard.guard, inverse)
				return false
			}
		}
		if inverse, known := conditionInverse[instr.Cond]; known && guard.valid {
			// The taken path knows what the fall-through of the
			// complementary branch would: `cmp wI, wL; b.lo header` carries
			// wI < wL to the header — a bottom-tested loop's back edge
			// (Oak.Assembler.index_access, the same fact as `b.hs exit`'s
			// fall-through). The facts are applied for the arrival alone.
			savedIdx := map[int]idxFact{}
			for reg, fact := range c.idxFacts {
				savedIdx[reg] = fact
			}
			savedMins := map[*spanFact][2]int64{}
			for _, fact := range c.spans {
				has := int64(0)
				if fact.hasMin {
					has = 1
				}
				savedMins[fact] = [2]int64{has, fact.minLen}
			}
			c.guardFacts(guard, inverse)
			c.branch(instr, false)
			c.idxFacts = savedIdx
			for fact, saved := range savedMins {
				fact.hasMin, fact.minLen = saved[0] != 0, saved[1]
			}
		} else {
			c.branch(instr, false)
		}
		c.guardFacts(guard, instr.Cond)
		return false
	case "retaa", "retab":
		return c.ret(instr) // an authenticated return
	case "braa", "brab", "braaz", "brabz":
		for _, reg := range registerOperands(instr.Operands) {
			c.read(instr, reg)
		}
		if c.disp != 0 {
			c.errorf(instr.Line, "%s with sp displacement %d: the frame must be fully released", instr.Mnemonic, c.disp)
		}
		c.unreachable = true
		return true
	case "blraa", "blrab", "blraaz", "blrabz":
		for _, reg := range registerOperands(instr.Operands) {
			c.read(instr, reg)
		}
		c.indirectCall(instr)
		return false
	case "bti", "sb", "dgh":
		return false
	case "wfet", "wfit":
		c.read(instr, instr.Operands[0].(Register))
		return false
	case "setf8", "setf16":
		c.read(instr, instr.Operands[0].(Register))
		c.flagsValid = true
		return false
	case "rmif":
		if !c.flagsValid {
			c.errorf(instr.Line, "rmif rotates flags no dominating instruction produced")
		}
		c.read(instr, instr.Operands[0].(Register))
		if shift := instr.Operands[1].(Immediate).Value; shift < 0 || shift > 63 {
			c.errorf(instr.Line, "rmif: shift %d is not below 64", shift)
		}
		if mask := instr.Operands[2].(Immediate).Value; mask < 0 || mask > 15 {
			c.errorf(instr.Line, "rmif: mask %d is not a 4-bit flag pattern", mask)
		}
		c.flagsValid = true
		return false
	case "axflag", "xaflag":
		if !c.flagsValid {
			c.errorf(instr.Line, "%s converts flags no dominating instruction produced", instr.Mnemonic)
		}
		return false
	case "fcadd", "fcmla":
		if rotation := instr.Operands[len(instr.Operands)-1].(Immediate).Value; rotation%90 != 0 || rotation < 0 || rotation > 270 || (instr.Mnemonic == "fcadd" && rotation != 90 && rotation != 270) {
			c.errorf(instr.Line, "%s: rotation #%d is not one of the encodable rotations", instr.Mnemonic, rotation)
		}
	case "br":
		// An indirect terminal transfer: the frame is released and the
		// callee-saved obligations met, as for ret; the target is unknown.
		c.read(instr, instr.Operands[0].(Register))
		if c.disp != 0 {
			c.errorf(instr.Line, "br with sp displacement %d: the frame must be fully released", c.disp)
		}
		for num := 19; num <= 30; num++ {
			if state := c.calleeSaved[num]; state.written && !state.restored {
				c.errorf(instr.Line, "br without restoring callee-saved x%d", num)
			}
		}
		c.unreachable = true
		return true
	case "blr":
		c.read(instr, instr.Operands[0].(Register))
		c.indirectCall(instr)
		return false
	case "brk", "hlt":
		// A trap: control never continues.
		c.unreachable = true
		return true
	case "svc", "hvc", "smc":
		// An exception to a higher level: the handler owns the caller-saved
		// state, as a callee does.
		c.clobberCallerSaved()
		return false
	case "wfe", "wfi", "sev", "sevl", "yield", "csdb", "esb", "hint", "clrex", "ssbb", "pssbb":
		return false
	case "dc", "ic", "tlbi", "at", "cfp", "cpp", "dvp":
		// Maintenance operations read their address register.
		if reg, isReg := lastRegister(instr.Operands); isReg {
			c.read(instr, reg)
		}
		return false
	case "cfinv":
		if !c.flagsValid {
			c.errorf(instr.Line, "cfinv inverts flags no dominating instruction produced")
		}
		return false
	case "cbz", "cbnz", "tbz", "tbnz":
		// Compare-and-branch: reads its register, needs no flags; a bit
		// test names a bit inside the register.
		reg := instr.Operands[0].(Register)
		c.read(instr, reg)
		if imm, isBitTest := instr.Operands[1].(Immediate); isBitTest {
			if imm.Value < 0 || imm.Value >= int64(widthOf(reg.Class)) {
				c.errorf(instr.Line, "%s: bit %d is outside %s", instr.Mnemonic, imm.Value, reg.Text)
			}
		}
		if instr.Mnemonic == "cbz" && reg.Class == ClassW {
			// The taken edge knows the register is zero: recorded with the
			// arrival so a version of the target can read it (and decide a
			// later test of the same register).
			prior, had := c.constFacts[reg.Num]
			c.constFacts[reg.Num] = 0
			c.branch(instr, false)
			if had {
				c.constFacts[reg.Num] = prior
			} else {
				delete(c.constFacts, reg.Num)
			}
		} else {
			c.branch(instr, false)
		}
		if instr.Mnemonic == "cbz" && reg.Class == ClassW {
			// The fall-through knows this unsigned value is nonzero. When it
			// is a span length, that is exactly the minimum length one needed
			// by element zero (Oak.Forwarding.unsigned_lt_one_is_zero). The
			// branch state was captured above, so the taken edge gains no such
			// fact; a stronger existing minimum is preserved.
			for _, fact := range c.spans {
				if fact.holdsLen(reg.Num) && (!fact.hasMin || fact.minLen < 1) {
					fact.hasMin, fact.minLen = true, 1
				}
			}
		}
		// A context that knows the register's value decides the branch:
		// when it is always taken the fall-through is unreachable here.
		if c.pinnedState != nil && (instr.Mnemonic == "cbz" || instr.Mnemonic == "cbnz") {
			if value, known := c.constFacts[reg.Num]; known {
				if (instr.Mnemonic == "cbz") == (value == 0) {
					c.contextDead = true
				}
			}
		}
		if fact, has := c.condFacts[reg.Num]; has && (instr.Mnemonic == "cbz" || instr.Mnemonic == "cbnz") {
			// `cbz wB` leaves when the condition failed, so its
			// fall-through has the condition: read as `b.<not cond>`;
			// `cbnz wB` the reverse (Oak.Assembler.cset_cbz, cset_cbnz).
			cond := fact.cond
			if instr.Mnemonic == "cbz" {
				cond = invertCondition(fact.cond)
			}
			c.guardFacts(fact.cmp, cond)
		}
		return false
	case "bl":
		c.call(instr)
		return false
	case "ret":
		if len(instr.Operands) == 1 {
			c.read(instr, instr.Operands[0].(Register)) // ret xN: an explicit return address
		}
		return c.ret(instr)
	case "eret", "eretaa", "eretab":
		if !c.never && c.hasResult {
			c.errorf(instr.Line, "eret from a function with a result: exception return never delivers %s", typeText(c.fn.Signature.ReturnType))
		}
		c.unreachable = true
		return true
	case "mrs":
		c.systemRegister(instr, instr.Operands[1].(SysReg).Name, true)
		c.write(instr, instr.Operands[0].(Register))
		return false
	case "msr":
		if reg, isReg := instr.Operands[1].(Register); isReg {
			c.systemRegister(instr, instr.Operands[0].(SysReg).Name, false)
			c.read(instr, reg)
		}
		// `msr field, #imm` writes a PSTATE field from a constant; the
		// field names are the encoder's table.
		return false
	case "dmb", "dsb", "isb", "nop":
		return false
	case "adrl":
		// The address of a constant data symbol of the program: a read-only
		// region of its size (docs/spec/94-assembler.md §9, constant
		// tables); element reads inside it take the guarded-index idiom of
		// a record's array (regionAccess).
		dest := instr.Operands[0].(Register)
		sym, isSym := instr.Operands[1].(Symbol)
		if !isSym {
			c.errorf(instr.Line, "adrl takes a data symbol")
			return false
		}
		table, known := c.fn.Tables[sym.Name]
		if !known {
			c.errorf(instr.Line, "adrl %s: not a constant data symbol of the program", sym.Name)
			return false
		}
		c.write(instr, dest)
		c.regions[dest.Num] = region{size: table.Size, source: sym.Name}
		return false
	}

	if spec.memory {
		c.memoryAccess(instr, matched)
		// A byte or halfword loaded zero-extended is below 2^8 or 2^16: the
		// constant guard a table indexed by a loaded byte carries without a
		// compare (Oak.Assembler.narrow_value_bound; the typechecker proves
		// `TABLE[u32(unit)]` for a u8 over a 256-entry table).
		if (instr.Mnemonic == "ldrb" || instr.Mnemonic == "ldrh") && len(instr.Operands) == 2 {
			if dest, isReg := instr.Operands[0].(Register); isReg && dest.Class == ClassW && !dest.ZeroRegister() {
				bound := int64(256)
				if instr.Mnemonic == "ldrh" {
					bound = 65536
				}
				c.idxFacts[dest.Num] = idxFact{boundReg: -1, bound: bound}
			}
		}
		return false
	}
	// csel/cset consume flags under the same dominance rule as b.cond.
	if spec.readsFlags && !c.flagsValid {
		c.errorf(instr.Line, "%s consumes flags no dominating instruction produced (cmp/adds/subs must precede it with no intervening label or call)", instr.Mnemonic)
	}

	// Data processing: reads then write; sp arithmetic moves the frame.
	regs := registerOperands(instr.Operands)
	if len(regs) == 0 {
		return false
	}
	dest := regs[0]
	for _, source := range regs[1:] {
		c.read(instr, source)
	}
	if pacTransparent(instr.Mnemonic) {
		return false // signing the link register is not a tracked write
	}
	if pacInPlace(instr.Mnemonic) {
		c.read(instr, dest)
	}
	switch instr.Mnemonic {
	case "bfm", "sbfm", "ubfm":
		// Raw bit-field moves: rotation and field end both below the width.
		for _, i := range []int{2, 3} {
			if v := instr.Operands[i].(Immediate).Value; v < 0 || v >= int64(widthOf(dest.Class)) {
				c.errorf(instr.Line, "%s: immediate %d is not below the width of %s", instr.Mnemonic, v, dest.Text)
			}
		}
		if instr.Mnemonic == "bfm" {
			c.read(instr, dest)
		}
	case "ubfx", "ubfiz", "sbfx", "sbfiz", "bfi", "bfxil", "bfc":
		// Bit-field immediates: a field of width >= 1 starting at lsb >= 0,
		// inside the register (bfc has no source operand).
		lsbAt := 2
		if instr.Mnemonic == "bfc" {
			lsbAt = 1
		}
		lsb, width := instr.Operands[lsbAt].(Immediate).Value, instr.Operands[lsbAt+1].(Immediate).Value
		if lsb < 0 || width < 1 || lsb+width > int64(widthOf(dest.Class)) {
			c.errorf(instr.Line, "%s: field [%d, %d) is not inside %s", instr.Mnemonic, lsb, lsb+width, dest.Text)
		}
		switch instr.Mnemonic {
		case "bfi", "bfxil", "bfc":
			c.read(instr, dest) // the insert or clear keeps the destination's other bits
		}
	case "movk":
		c.read(instr, dest) // the insert keeps the other halfwords
	case "extr":
		if lsb := instr.Operands[3].(Immediate).Value; lsb < 0 || lsb >= int64(widthOf(dest.Class)) {
			c.errorf(instr.Line, "extr: lsb %d is not below the width of %s", lsb, dest.Text)
		}
	case "ccmp", "ccmn":
		// A conditional compare reads its first operand and an nzcv immediate.
		if nzcv := instr.Operands[2].(Immediate).Value; nzcv < 0 || nzcv > 15 {
			c.errorf(instr.Line, "ccmp: nzcv immediate %d is not a 4-bit flag pattern", nzcv)
		}
		c.read(instr, dest)
		c.flagsValid = true
		return false
	}
	if instr.Mnemonic == "cmp" || instr.Mnemonic == "tst" || instr.Mnemonic == "cmn" {
		c.read(instr, dest) // cmp/cmn/tst: the first operand is a source
		c.flagsValid = true
		// Only 32-bit comparisons guard: a span length lives in the low half
		// of its register (the upper half is padding the contract never
		// defines), and an index is a 32-bit element count.
		if instr.Mnemonic == "cmp" && dest.Class == ClassW {
			switch right := instr.Operands[1].(type) {
			case Immediate:
				c.pendingCmp = cmpFact{valid: true, left: dest.Num, rightReg: -1, imm: right.Value}
			case Register:
				if k, isConst := c.constFacts[right.Num]; isConst && right.Class == ClassW && !right.ZeroRegister() {
					// A bound hoisted into a register (`movz w28, #2` before
					// a loop) guards as the immediate would.
					c.pendingCmp = cmpFact{valid: true, left: dest.Num, rightReg: -1, imm: k}
				} else if right.Class == ClassW && !right.ZeroRegister() {
					c.pendingCmp = cmpFact{valid: true, left: dest.Num, rightReg: right.Num}
				}
			}
		}
		return false
	}
	if dest.Class == ClassSP {
		imm, isImm := instr.Operands[2].(Immediate)
		if !isImm {
			c.errorf(instr.Line, "sp arithmetic needs an immediate")
			return false
		}
		if instr.Mnemonic == "sub" {
			c.moveSP(instr, imm.Value)
		} else {
			c.moveSP(instr, -imm.Value)
		}
		return false
	}
	// A movk inserts a halfword into a constant the register already holds:
	// the fact survives the write with the halfword replaced (a record
	// stride of 65 536 bytes or more is spelled movz then movk).
	priorConst, hadConst := c.constFacts[dest.Num]
	var priorPage string
	hadPage := false
	if len(regs) == 2 {
		priorPage, hadPage = c.globalPages[regs[1].Num]
	}
	// Facts an immediate add or sub carries from its source, read before
	// the write forgets a destination that is also the source:
	// `sub wT, wL, #K` on a span length gives the slack register
	// wT = len - K; `add wJ, wI, #k` under wI + K <= len gives
	// wJ + (K - k) <= len (a vector access k lanes on from a guarded index).
	var slack *slackFact
	var carried *idxFact
	var sum *sumFact
	// `and wD, wS, #M`: the result is at most M, so wD < M + 1 — the
	// constant guard a masked table or array index carries without a
	// compare (Oak.Assembler.masked_index_bound; the typechecker's
	// masked_under_length). A mask in a register the checker knows as a
	// constant counts too.
	if (instr.Mnemonic == "uxtb" || instr.Mnemonic == "uxth") && dest.Class == ClassW && len(instr.Operands) == 2 {
		// A zero-extended byte or halfword is below 2^8 or 2^16
		// (Oak.Assembler.narrow_value_bound).
		bound := int64(256)
		if instr.Mnemonic == "uxth" {
			bound = 65536
		}
		carried = &idxFact{boundReg: -1, bound: bound}
	}
	if instr.Mnemonic == "and" && dest.Class == ClassW && len(instr.Operands) == 3 {
		if src, isReg := instr.Operands[1].(Register); isReg && src.Class == ClassW {
			mask, isImm := instr.Operands[2].(Immediate)
			if mreg, isMReg := instr.Operands[2].(Register); isMReg && mreg.Class == ClassW {
				if value, known := c.constFacts[mreg.Num]; known {
					mask, isImm = Immediate{Value: value}, true
				}
			}
			if isImm && mask.Shift == 0 && mask.Value >= 0 && mask.Value < 1<<31 {
				carried = &idxFact{boundReg: -1, bound: mask.Value + 1}
			}
		}
	}
	if (instr.Mnemonic == "sub" || instr.Mnemonic == "add") && dest.Class == ClassW && len(instr.Operands) == 3 {
		if src, isReg := instr.Operands[1].(Register); isReg && src.Class == ClassW {
			// The constant: an immediate, or a register a movz just filled
			// (constFacts) — the generator spells wide or converted literals
			// through a register.
			k, isImm := instr.Operands[2].(Immediate)
			if kreg, isKReg := instr.Operands[2].(Register); isKReg && kreg.Class == ClassW {
				if value, known := c.constFacts[kreg.Num]; known {
					k, isImm = Immediate{Value: value}, true
				}
			}
			if isImm && k.Shift == 0 && k.Value == 0 && instr.Mnemonic == "add" {
				// `add wJ, wI, #0` is a copy: wJ carries wI's guard as a
				// `mov` would (Oak.SpanAlias.idxMeans_preserved).
				if f, has := c.idxFacts[src.Num]; has {
					carried = &f
				}
			}
			if isImm && k.Shift == 0 && k.Value > 0 {
				if instr.Mnemonic == "sub" {
					for _, fact := range c.spans {
						if fact.holdsLen(src.Num) {
							slack = &slackFact{len: fact.lengthBeside(dest.Num), k: k.Value}
							break
						}
					}
				} else if f, has := c.idxFacts[src.Num]; has && f.slack && f.bound > k.Value {
					carried = &idxFact{boundReg: f.boundReg, bound: f.bound - k.Value, slack: true, need: f.need, spanBase: f.spanBase}
				} else if has && instr.Mnemonic == "add" && f.boundReg < 0 && !f.slack && f.bound > 0 && f.bound <= maxUpperDiv-k.Value {
					// A constant bound raised by the offset: wI < B leaves
					// wI + j < B + j, the second and third words of a table
					// entry read from the scaled index
					// (Oak.Assembler.scaled_index_element). The sum is below
					// 2^31, so the 32-bit add does not wrap.
					carried = &idxFact{boundReg: -1, bound: f.bound + k.Value}
				}
				if instr.Mnemonic == "add" && dest.Num != src.Num {
					sum = &sumFact{idx: src.Num, k: k.Value}
				}
			}
		}
	}
	// Bounds through arithmetic (asm/bounds_arith.go): the midpoint, the
	// narrowing copy, and the shifts, read before the write.
	newUpper, newIdx, newMid := c.arithmeticFacts(instr, dest, regs)
	// The source's region before the write: an immediate add that narrows
	// a region in place (`add xA, xA, #48`, the second add of a field past
	// one immediate's reach) must still see it.
	var priorRegion region
	hadRegion := false
	if len(regs) >= 2 {
		priorRegion, hadRegion = c.regions[regs[1].Num]
	}
	// Address operands are read before the destination is written, even
	// when allocation reuses the base, index, stride, or length register.
	// Derive the bounded result now; keep none of the overwritten inputs'
	// old authority after write invalidates their facts.
	element, hasElement := c.elementBeforeWrite(instr, dest)
	c.write(instr, dest)
	if instr.Mnemonic == "cset" && guard.valid && c.flagsValid && len(instr.Operands) == 2 {
		if cond, isCond := instr.Operands[1].(Condition); isCond {
			c.condFacts[dest.Num] = condFact{cmp: guard, cond: strings.ToLower(cond.Code)}
		}
	}
	if slack != nil {
		c.slackFacts[dest.Num] = *slack
	}
	if sum != nil {
		if c.sumFacts == nil {
			c.sumFacts = map[int]sumFact{}
		}
		c.sumFacts[dest.Num] = *sum
	}
	if carried != nil {
		c.idxFacts[dest.Num] = *carried
	}
	c.applyArithmeticFacts(dest, newUpper, newIdx, newMid)
	c.deriveSpan(instr, dest, regs)
	c.deriveElement(instr, dest, priorRegion, hadRegion)
	if hasElement {
		c.regions[dest.Num] = element
	}
	c.deriveGlobal(instr, dest, regs, priorPage, hadPage)
	if instr.Mnemonic == "movk" && hadConst && dest.Class == ClassW && len(instr.Operands) == 2 {
		if imm, isImm := instr.Operands[1].(Immediate); isImm && imm.Value >= 0 && imm.Value <= 0xffff && imm.Shift%16 == 0 && imm.Shift < 32 {
			c.constFacts[dest.Num] = (priorConst &^ (0xffff << uint(imm.Shift))) | (imm.Value << uint(imm.Shift))
		}
	}
	if instr.Mnemonic == "mov" && len(regs) == 2 && len(instr.Operands) == 2 {
		if _, isReg := instr.Operands[1].(Register); isReg {
			c.aliasSpan(dest, regs[1])
		}
	}
	if instr.Mnemonic == "add" && len(regs) == 2 && regs[1].Class == ClassSP && dest.Class == ClassX {
		// `add xN, sp, #imm`: xN holds a frame address (an owned array's base).
		if imm, isImm := instr.Operands[2].(Immediate); isImm {
			if !c.dispKnown {
				c.errorf(instr.Line, "add %s, sp: the sp displacement is unknown here", dest.Text)
			} else {
				c.frameAddrs[dest.Num] = -c.disp + imm.Value
			}
		}
	}
	if spec.setsFlags {
		c.flagsValid = true
	}
	return false
}

// deriveGlobal records a global's address: `adrp xN, G` holds G's page
// when G is one of the function's declared globals (an adrp of any other
// symbol — a label, an external — leaves no fact, so memory through it is
// refused as through any unknown base), and `add xA, xN, :lo12:G` over
// that page holds G's address.
func (c *checker) deriveGlobal(instr Instruction, dest Register, regs []Register, priorPage string, hadPage bool) {
	switch instr.Mnemonic {
	case "adrp":
		if dest.Class != ClassX || len(instr.Operands) != 2 {
			return
		}
		sym, isSym := instr.Operands[1].(Symbol)
		if !isSym {
			return
		}
		if _, isGlobal := c.fn.Globals[sym.Name]; !isGlobal {
			return
		}
		c.globalPages[dest.Num] = sym.Name
	case "add":
		if dest.Class != ClassX || len(instr.Operands) != 3 || len(regs) != 2 {
			return
		}
		sym, isSym := instr.Operands[2].(Symbol)
		if !isSym || !sym.Lo12 {
			return
		}
		if !hadPage || priorPage != sym.Name {
			c.errorf(instr.Line, "add :lo12:%s over %s, which does not hold that symbol's page (adrp first)", sym.Name, regs[1].Text)
			return
		}
		if global := c.fn.Globals[sym.Name]; global.Aggregate {
			// A top-level record or array: a writable region of its size,
			// bounded as a record argument's memory is (regionAccess) and
			// yielding element regions under a constant guard.
			c.regions[dest.Num] = region{size: global.Size, writable: true}
			return
		}
		c.globalAddrs[dest.Num] = sym.Name
	}
}

// globalAccess admits the one access shape a global's cell takes: `[xA]`
// with no offset, index, or base update, one register, at exactly the
// scalar's width; the cell is writable (a constant global never reaches
// here — the compiler folds it).
func (c *checker) globalAccess(instr Instruction, matched form, mem Memory, name string, regs []Register, isStore bool) {
	global := c.fn.Globals[name]
	if mem.Mode != MemOffset || mem.Index != nil || mem.Offset != 0 {
		c.errorf(instr.Line, "%s: the global %s is one cell at its address; `[%s]` is the only access shape", instr.Mnemonic, name, mem.Base.Text)
		return
	}
	if len(regs) != 1 {
		c.errorf(instr.Line, "%s: the global %s is one scalar; a pair or structure access does not fit its cell", instr.Mnemonic, name)
		return
	}
	size := accessBytes(instr.Mnemonic, matched[0])
	if regs[0].Class == ClassV {
		size = memorySizeReg(instr.Mnemonic, regs[0])
	}
	if size != int64(global.Bits/8) {
		c.errorf(instr.Line, "%s: a %d-byte access to the global %s, a %d-byte %s", instr.Mnemonic, size, name, global.Bits/8, global.Type)
		return
	}
	if !isStore {
		c.write(instr, regs[0])
	}
}

func registerOperands(operands []Operand) []Register {
	var regs []Register
	for _, operand := range operands {
		if list, isList := operand.(RegisterList); isList {
			regs = append(regs, list.Regs...)
			continue
		}
		if reg, ok := operandRegister(operand); ok {
			regs = append(regs, reg)
		}
	}
	return regs
}

func lastImmediate(operands []Operand) (Immediate, bool) {
	for _, operand := range operands {
		if imm, ok := operand.(Immediate); ok {
			return imm, true
		}
	}
	return Immediate{}, false
}

func describeOperands(operands []Operand) string {
	parts := make([]string, 0, len(operands))
	for _, operand := range operands {
		switch o := operand.(type) {
		case Register:
			parts = append(parts, o.Text+":"+o.Class.String())
		case Immediate:
			parts = append(parts, fmt.Sprintf("#%d", o.Value))
		case Memory:
			parts = append(parts, "[mem]")
		default:
			parts = append(parts, operand.operandKind())
		}
	}
	return "(" + strings.Join(parts, ", ") + ")"
}

// read enforces "no uninitialized reads": a source must be bound, written,
// sp, or a zero register.
func (c *checker) read(instr Instruction, reg Register) {
	switch reg.Class {
	case ClassSP, ClassZA, ClassZT:
		return
	case ClassV, ClassZ:
		if c.writtenV[reg.Num] {
			return
		}
		if calleeSavedVector(reg.Num) && !c.vZeroed {
			return // d8–d15 carry the caller's values on entry
		}
		if c.boundVector(reg.Num) && !c.vZeroed {
			return
		}
		if c.boundVector(reg.Num) {
			c.errorf(instr.Line, "read of %s after smstart/smstop zeroed the vector registers (the bound value is gone)", reg.Text)
			return
		}
		c.errorf(instr.Line, "read of %s before any write or binding", reg.Text)
		return
	case ClassP, ClassPN:
		if !c.writtenP[reg.Num] {
			c.errorf(instr.Line, "read of %s before any write (predicates hold no value on entry, and smstart zeroes them)", reg.Text)
		}
		return
	}
	if reg.ZeroRegister() || calleeSavedRegister(reg.Num) {
		return // callee-saved registers carry the caller's values on entry
	}
	if !c.bound[reg.Num] && !c.written[reg.Num] {
		c.errorf(instr.Line, "read of %s before any write or binding (uninitialized register)", reg.Text)
	}
}

func (c *checker) boundVector(num int) bool {
	for name, class := range c.paramClass {
		if class == ClassV && c.paramRegister[name] == num {
			return true
		}
	}
	return false
}

// write enforces authority: a destination is a bound parameter register,
// the result register, or a declared clobber. wN/xN alias: writing either
// width is a write of the physical register.
func (c *checker) write(instr Instruction, reg Register) {
	if reg.Class == ClassW || reg.Class == ClassX {
		// Every equality the register took part in lapses: its own pair
		// and every register paired with it.
		if _, equal := c.lenEqual[reg.Num]; equal {
			delete(c.lenEqual, reg.Num)
		}
		for key, value := range c.lenEqual {
			if value == reg.Num {
				delete(c.lenEqual, key)
			}
		}
	}
	if reg.Class == ClassW || reg.Class == ClassX {
		delete(c.sumFacts, reg.Num)
		for r, f := range c.sumFacts {
			if f.idx == reg.Num {
				delete(c.sumFacts, r)
			}
		}
	}
	if reg.Class == ClassSP {
		c.errorf(instr.Line, "sp may only move by add/sub sp, sp, #imm or pre/post-index addressing")
		return
	}
	if reg.Class == ClassV || reg.Class == ClassZ {
		if !c.clobberV[reg.Num] && !c.boundVector(reg.Num) && !(c.hasResult && c.resultClass == ClassV && reg.Num == 0) {
			c.errorf(instr.Line, "write to undeclared register %s: declare it with `clobber v%d`", reg.Text, reg.Num)
			return
		}
		if state, isSaved := c.calleeSavedV[reg.Num]; isSaved {
			if !state.saved {
				c.errorf(instr.Line, "write to callee-saved %s before saving it to the frame (str/stp its d view into the declared frame first; d8–d15 are the caller's under AAPCS64)", reg.Text)
				return
			}
			state.written = true
			state.restored = false
		}
		c.writtenV[reg.Num] = true
		return
	}
	if reg.Class == ClassP || reg.Class == ClassPN {
		if !c.clobberP[reg.Num] {
			c.errorf(instr.Line, "write to undeclared predicate %s: declare it with `clobber p%d`", reg.Text, reg.Num)
			return
		}
		c.writtenP[reg.Num] = true
		return
	}
	if reg.Class == ClassZA || reg.Class == ClassZT {
		return
	}
	if reg.ZeroRegister() {
		return
	}
	// The result register — x0, and x1 too for a record result of two
	// chunks (docs/spec/94-assembler.md §7, composites) — is writable
	// without a clobber declaration.
	isResult := c.hasResult && c.resultClass != ClassV && (reg.Num == 0 || (c.resultRegs == 2 && reg.Num == 1))
	if !c.bound[reg.Num] && !c.clobbered[reg.Num] && !isResult {
		c.errorf(instr.Line, "write to undeclared register %s: bind it, or declare it with `clobber %s`", reg.Text, reg.Text)
		return
	}
	if state, isSaved := c.calleeSaved[reg.Num]; isSaved {
		if !state.saved {
			c.errorf(instr.Line, "write to callee-saved %s before saving it to the frame (str/stp it into the declared frame first)", reg.Text)
			return
		}
		state.written = true
		state.restored = false
	}
	c.written[reg.Num] = true
	// Moving a span base forgets the span; touching a length register
	// forgets its guard; touching an index or its bound forgets the
	// index fact.
	c.forgetRegisterFacts(reg.Num)
}

// forgetRegisterFacts drops what a general register's old value supported:
// the span whose base it was, its place among a span's length registers,
// an index fact on it or bounded by it, a frame address in it.
func (c *checker) forgetRegisterFacts(num int) {
	// A register proven to hold the old value (another register holding
	// the same span length, its lenEqual partner, the same constant) takes
	// its place as the bound of the facts naming it; without one they die.
	equal := c.equalRegister(num)
	delete(c.spans, num)
	// The spans this register measured, read before dropLen forgets it.
	// Exactly one is required to re-key a fact to a span: were two spans
	// to share the register, the fact would name no single length.
	measured, ambiguous := -1, false
	for base, fact := range c.spans {
		if fact.lenRegs[num] {
			if measured >= 0 {
				ambiguous = true
			}
			measured = base
		}
	}
	for _, fact := range c.spans {
		fact.dropLen(num)
	}
	// A fact re-keyed to a span dies with that span's base register: a
	// span later bound at the same register is a different span.
	delete(c.idxFacts, num)
	for index, fact := range c.idxFacts {
		if fact.boundReg == lenOfSpan && fact.spanBase == num {
			delete(c.idxFacts, index)
		}
	}
	for index, fact := range c.idxFacts {
		if fact.boundReg != num {
			continue
		}
		switch {
		case equal >= 0 && equal != index:
			fact.boundReg = equal
			c.idxFacts[index] = fact
		case measured >= 0 && !ambiguous && measured != index:
			// No register holds the length any more, but the span does:
			// the fact is about the span's length, not about the register
			// that happened to carry it.
			fact.boundReg, fact.spanBase = lenOfSpan, measured
			c.idxFacts[index] = fact
		default:
			delete(c.idxFacts, index)
		}
	}
	c.forgetArithmeticFacts(num, equal)
	delete(c.slackFacts, num)
	for reg, fact := range c.slackFacts {
		if fact.len == num {
			delete(c.slackFacts, reg)
		}
	}
	delete(c.condFacts, num)
	for reg, fact := range c.condFacts {
		if fact.cmp.left == num || fact.cmp.rightReg == num {
			delete(c.condFacts, reg)
		}
	}
	for addr, fact := range c.slotIdx {
		if fact.boundReg == num {
			delete(c.slotIdx, addr)
		}
	}
	delete(c.loadedFrom, num)
	delete(c.frameAddrs, num)
	delete(c.regions, num)
	delete(c.globalPages, num)
	delete(c.globalAddrs, num)
	delete(c.leFacts, num)
	for reg, bound := range c.leFacts {
		if bound == num {
			delete(c.leFacts, reg)
		}
	}
	delete(c.diffFacts, num)
	for reg, fact := range c.diffFacts {
		if fact.len == num || fact.start == num {
			delete(c.diffFacts, reg)
		}
	}
	delete(c.subFacts, num)
	for reg, fact := range c.subFacts {
		if fact.len == num || fact.start == num {
			delete(c.subFacts, reg)
		}
	}
	delete(c.constFacts, num)
}

// deriveSpan advances the subslice idiom: `sub wT, wL, wS` under wS <= wL
// records wT = wL - wS; `add xD, xB, wS, uxtw #s` over a span at xB with
// length wL, with some wN proven <= wL - wS and s the element size's log2,
// derives the span at xD whose length registers are those wN.
func (c *checker) deriveSpan(instr Instruction, dest Register, regs []Register) {
	switch instr.Mnemonic {
	case "sub":
		if dest.Class != ClassW || len(instr.Operands) != 3 {
			return
		}
		l, okL := instr.Operands[1].(Register)
		s, okS := instr.Operands[2].(Register)
		if !okL || !okS || l.Class != ClassW || s.Class != ClassW || dest.Num == l.Num || dest.Num == s.Num {
			return
		}
		if bound, isLE := c.leFacts[s.Num]; isLE && bound == l.Num {
			c.diffFacts[dest.Num] = diffFact{len: l.Num, start: s.Num}
		}
	case "add":
		if dest.Class != ClassX || len(instr.Operands) != 3 {
			return
		}
		base, okB := instr.Operands[1].(Register)
		ext, okE := instr.Operands[2].(Extended)
		if !okB || !okE || base.Class != ClassX || ext.Kind != "uxtw" || ext.Reg.Class != ClassW || dest.Num == base.Num {
			return
		}
		fact, isSpan := c.spans[base.Num]
		if !isSpan || int64(1)<<uint(ext.Amount) != fact.elem {
			return
		}
		lens := map[int]bool{}
		primary := -1
		for n, sub := range c.subFacts {
			if sub.start == ext.Reg.Num && fact.holdsLen(sub.len) {
				lens[n] = true
				if primary < 0 || n < primary {
					primary = n
				}
			}
		}
		if primary < 0 {
			return
		}
		// One length. Each such wN is a count the guards admit, and two of
		// them may hold different counts: read as registers of one length,
		// a proof of four elements against the larger and a slack
		// difference of the smaller (which wraps) admitted sixteen bytes
		// at any index. The derived span's length is the primary's count;
		// another register stays beside it only where both hold one known
		// constant. A copy made after the derivation joins as any length
		// copy does.
		for n := range lens {
			if n == primary {
				continue
			}
			k, isConst := c.constFacts[n]
			if kp, primaryConst := c.constFacts[primary]; !isConst || !primaryConst || k != kp {
				delete(lens, n)
			}
		}
		derived := &spanFact{lenReg: primary, elem: fact.elem, writable: fact.writable, record: fact.record, lenRegs: lens}
		// A count register holding a constant is the derived span's exact
		// length: the fixed-size page `subslice(keys, start, u32(512))`
		// has minimum length 512, so an index guarded below the constant
		// (a compare against a register holding it) is inside it.
		for n := range lens {
			if k, isConst := c.constFacts[n]; isConst && k >= 0 && (!derived.hasMin || k < derived.minLen) {
				derived.hasMin, derived.minLen = true, k
			}
		}
		c.spans[dest.Num] = derived
	}
}

// deriveElement records constants and immediate region tails after a write:
// `movz wK, #c` / `mov wK, #c` records the constant; `add xD, xS, #imm`
// over the source's saved region of n bytes with 0 <= imm <= n makes xD
// its n-imm byte tail. Indexed ADD/UMADDL addresses are derived separately
// by elementBeforeWrite, before any input facts can be invalidated. It also
// folds `udiv` of two known constants, which is how the entry count of a
// constant table reaches the compare that guards the search
// (docs/spec/94-assembler.md §7, "the divided bound").
func (c *checker) deriveElement(instr Instruction, dest Register, priorRegion region, hadRegion bool) {
	switch instr.Mnemonic {
	case "movz", "mov":
		if dest.Class != ClassW || len(instr.Operands) != 2 {
			return
		}
		// The constant a `movz`/`mov` leaves in the register, and with it
		// the index bound k < k + 1 (Oak.Assembler.constant_index_bound):
		// a constant element read the typechecker proved needs no compare
		// of its own, the span's proven minimum admitting it. Zero is
		// spelled `mov wD, wzr`, the lowering's form for it.
		value, known := int64(0), false
		if imm, isImm := instr.Operands[1].(Immediate); isImm && imm.Value >= 0 && imm.Shift >= 0 && imm.Shift < 32 && imm.Shift%16 == 0 {
			value, known = imm.Value<<uint(imm.Shift), true
		}
		if src, isReg := instr.Operands[1].(Register); isReg && src.Class == ClassW {
			switch {
			case src.ZeroRegister():
				value, known = 0, true
			default:
				// A copy of a register holding a constant carries the bound
				// as the immediate form does. A search's bound register is
				// initialized this way (`hi = entries`), and without the
				// bound here nothing survives the loop header's meet: the
				// back edge writes the register, so its constant is gone
				// and only a fact both sides state can be kept.
				if k, isConst := c.constFacts[src.Num]; isConst && k >= 0 {
					value, known = k, true
				}
			}
		}
		if known {
			c.constFacts[dest.Num] = value
			c.idxFacts[dest.Num] = idxFact{boundReg: -1, bound: value + 1}
		}
	case "add":
		if dest.Class != ClassX || len(instr.Operands) != 3 {
			return
		}
		base, okB := instr.Operands[1].(Register)
		if !okB || base.Class != ClassX {
			return
		}
		switch tail := instr.Operands[2].(type) {
		case Immediate:
			// `add xD, xB, #imm` or `#imm, lsl #12` (a field past 4095
			// bytes into a large element) narrows the region by the value —
			// in place too (`add xA, xA, #48`, the second add reaching a
			// field past one immediate: the OS pilot's N8), read from the
			// region the source held before the write.
			if hadRegion && (tail.Shift == 0 || tail.Shift == 12) {
				if value, exact := shiftedNonnegative(tail.Value, tail.Shift); exact {
					if narrowed, ok := narrowRegion(priorRegion, value); ok {
						c.regions[dest.Num] = narrowed
					}
				}
			}
		}
	case "udiv":
		// A quotient of two known constants is a known constant: the
		// generator spells `len(table) / 3` as `movz` of the length, `movz`
		// of the divisor, and `udiv`, and the entry count it computes is
		// what the search's index is then guarded below.
		if dest.Class != ClassW || len(instr.Operands) != 3 {
			return
		}
		numerator, okN := instr.Operands[1].(Register)
		divisor, okD := instr.Operands[2].(Register)
		if !okN || !okD || numerator.Class != ClassW || divisor.Class != ClassW {
			return
		}
		n, knownN := c.constFacts[numerator.Num]
		d, knownD := c.constFacts[divisor.Num]
		if knownN && knownD && n >= 0 && d >= 1 {
			c.constFacts[dest.Num] = n / d
		}
	}
}

// elementBeforeWrite derives only an address result, from the complete
// pre-instruction state. It never mutates that state or preserves the base's
// span/length authority in the destination. The same elementRegionOf decision
// applies whether or not the destination aliases any input register.
func (c *checker) elementBeforeWrite(instr Instruction, dest Register) (region, bool) {
	if dest.Class != ClassX || dest.ZeroRegister() {
		return region{}, false
	}
	switch instr.Mnemonic {
	case "add":
		if len(instr.Operands) != 3 {
			return region{}, false
		}
		base, okB := instr.Operands[1].(Register)
		tail, okT := instr.Operands[2].(Extended)
		if okB && okT && base.Class == ClassX && !base.ZeroRegister() &&
			tail.Kind == "uxtw" && tail.Reg.Class == ClassW && !tail.Reg.ZeroRegister() &&
			tail.Amount >= 0 && tail.Amount <= 4 {
			return c.elementRegion(base, tail.Reg.Num, int64(1)<<uint(tail.Amount))
		}
	case "umaddl":
		if len(instr.Operands) != 4 {
			return region{}, false
		}
		index, okI := instr.Operands[1].(Register)
		stride, okS := instr.Operands[2].(Register)
		base, okB := instr.Operands[3].(Register)
		if !okI || !okS || !okB || index.Class != ClassW || stride.Class != ClassW ||
			base.Class != ClassX || index.ZeroRegister() || stride.ZeroRegister() || base.ZeroRegister() {
			return region{}, false
		}
		if size, known := c.constFacts[stride.Num]; known && size > 0 {
			return c.elementRegion(base, index.Num, size)
		}
	}
	return region{}, false
}

// elementRegion derives xE = xB + wI·size as a region of size bytes: over
// a frame address xB when wI is guarded below a constant K and every one
// of the K elements lies inside the declared frame; over a span at xB
// whose elements are size bytes when wI is guarded below the span's
// length (or below a constant its proven minimum length covers) — the
// element of a span of records, writable iff the span is; over a bounded
// region at xB (a constant table, docs/spec/94-assembler.md §9) when wI
// is guarded below a constant K with K·size inside the region.
func (c *checker) elementRegion(base Register, index int, size int64) (region, bool) {
	bound, guarded := c.idxFacts[index]
	if !guarded {
		return region{}, false
	}
	// A bound against a register proven equal to this span's length
	// (`cmp wA, wB; b.ne`, lenEqual) is a bound against the length: the
	// registers hold one value (Oak.Assembler.index_under_equal_len), so
	// the decision below reads it as the span's own — `len(a) == len(b) ?
	// { … }` with a slack test over `a` guarding the same lanes of `b`.
	if sp := c.spans[base.Num]; sp != nil && bound.boundReg >= 0 && !sp.holdsLen(bound.boundReg) {
		if other := c.equalLenReg(sp, bound.boundReg); other >= 0 {
			bound.boundReg = other
		}
	}
	var frameAddr *int64
	if addr, isFrame := c.frameAddrs[base.Num]; isFrame {
		frameAddr = &addr
	}
	var extent *region
	if r, isRegion := c.regions[base.Num]; isRegion {
		r = narrowRecordArrayRegion(c.fn.Composites, r)
		extent = &r
	}
	return elementRegionOf(c.fn.Frame, frameAddr, c.spans[base.Num], extent, bound, size)
}

// elementRegionOf is the decision of elementRegion over the facts on the
// base — maintained line for line with Oak.CheckerRefinement.elementRegion
// (spec/lean/Oak/CheckerRefinement.lean), which proves every byte of an
// access inside the derived region lies inside the object the base
// addresses; asm/checker_refinement_test.go renders the decisions the Lean
// file states as examples. A frame address: the K elements of size bytes
// must lie inside the frame, under an immediate guard. A span of elements
// of this size: under the slack guard wI + K <= len (with len >= K, so
// the subtraction did not wrap; K > 0 where the fact is recorded) the K
// elements from wI lie inside the span (Oak.Assembler.index_access_lanes),
// a region of K elements for a vector access (nativegen/simd.go);
// otherwise one element under a register bound holding the length, or
// an immediate bound below the proven minimum. A bounded region (a
// constant table's address, adrl): the K elements must lie inside it.
func elementRegionOf(frame int64, frameAddr *int64, span *spanFact, extent *region, bound idxFact, size int64) (region, bool) {
	if frameAddr != nil {
		addr := *frameAddr
		if bound.boundReg >= 0 || bound.bound <= 0 || addr < -frame || addr+bound.bound*size > 0 {
			return region{}, false
		}
		return region{size: size, writable: true}, true
	}
	if span != nil && span.elem == size {
		if bound.slack && bound.boundReg >= 0 && span.holdsLen(bound.boundReg) && span.hasMin && bound.need <= span.minLen {
			return region{size: size * bound.bound, writable: span.writable}, true
		}
		// A slack fact is exact only under len >= K (the subtraction did
		// not wrap): without the minimum it admits nothing, not even one
		// element (Oak.Assembler.slack_guard needs its hypothesis).
		inBounds := (!bound.slack && bound.boundReg >= 0 && span.holdsLen(bound.boundReg)) || (bound.boundReg < 0 && span.hasMin && bound.bound <= span.minLen)
		if inBounds {
			out := region{size: size, writable: span.writable}
			if place, exact := exactSpanRecord(span, bound, size); exact {
				out.record, out.recordOffset = place.name, place.offset
			}
			return out, true
		}
		return region{}, false
	}
	if extent != nil && bound.boundReg < 0 && bound.bound > 0 && bound.bound*size <= extent.size {
		return region{size: size, writable: extent.writable}, true
	}
	return region{}, false
}

// recordPlace is nominal byte provenance within one exact record element.
// It is deliberately not a permission, ownership, memory-type, or publication
// fact and is not accepted solely from assembly text: the checked Oak
// signature and compiler-supplied composite layout must agree first.
type recordPlace struct {
	name   string
	offset int64
}

// shiftedNonnegative computes an int64 left shift without allowing a negative
// input, an invalid count, or signed overflow to wrap into a plausible offset.
func shiftedNonnegative(value, shift int64) (int64, bool) {
	if value < 0 || shift < 0 || shift >= 63 || value > math.MaxInt64>>uint(shift) {
		return 0, false
	}
	return value << uint(shift), true
}

// exactSpanRecord returns nominal provenance only for the ordinary one-element
// branch of elementRegionOf. Slack-derived multi-element regions intentionally
// lose it: one record-relative offset cannot describe several elements.
func exactSpanRecord(span *spanFact, bound idxFact, size int64) (recordPlace, bool) {
	if span == nil || span.record == "" || span.elem != size || bound.slack {
		return recordPlace{}, false
	}
	inBounds := (bound.boundReg >= 0 && span.holdsLen(bound.boundReg)) ||
		(bound.boundReg < 0 && span.hasMin && bound.bound <= span.minLen)
	if !inBounds {
		return recordPlace{}, false
	}
	return recordPlace{name: span.record}, true
}

// narrowRecordPlace advances exact nominal provenance by a nonnegative byte
// offset. Signed overflow or malformed provenance fails closed.
func narrowRecordPlace(place recordPlace, offset int64) (recordPlace, bool) {
	if place.name == "" || place.offset < 0 || offset < 0 {
		return recordPlace{}, false
	}
	next := place.offset + offset
	if next < place.offset {
		return recordPlace{}, false
	}
	return recordPlace{name: place.name, offset: next}, true
}

// narrowRegion is the current immediate-add tail rule with provenance carried
// only when its nonnegative arithmetic remains exact. Invalid provenance is
// discarded without changing the pre-existing byte-region decision.
func narrowRegion(extent region, offset int64) (region, bool) {
	if offset < 0 || offset > extent.size {
		return region{}, false
	}
	out := region{size: extent.size - offset, writable: extent.writable, source: extent.source}
	if place, ok := narrowRecordPlace(recordPlace{name: extent.record, offset: extent.recordOffset}, offset); ok {
		out.record, out.recordOffset = place.name, place.offset
	}
	return out, true
}

// regionAdmits is the arithmetic of regionAccess (Oak.CheckerRefinement.regionAdmits):
// an access of size bytes at [xR, #off] (index nil) or [xR, wJ, uxtw]
// under the constant guard wJ < bound inside a region, a store needing a
// writable one. The operand shapes and the alignment stay regionAccess's.
func regionAdmits(extent region, isStore bool, off, size int64, index *idxFact) bool {
	if isStore && !extent.writable {
		return false
	}
	if index != nil {
		return index.boundReg < 0 && index.bound*size <= extent.size
	}
	return 0 <= off && off+size <= extent.size
}

// frameArrayAdmits is the arithmetic of frameArrayAccess
// (Oak.CheckerRefinement.frameArrayAdmits): through the entry-relative
// frame address base, [xN, #off] inside the frame, or [xN, wI, uxtw] under
// the constant guard wI < bound with the bound elements inside it.
func frameArrayAdmits(frame, base, off, size int64, index *idxFact) bool {
	if index != nil {
		return index.boundReg < 0 && -frame <= base && base+index.bound*size <= 0
	}
	return -frame <= base+off && base+off+size <= 0
}

// aliasSpan records a register move that copies a span's base or length:
// `mov xD, xB` makes xD a base of the same span, `mov wD, wL` makes wD a
// length register of every span wL measures — so a span can be parked in
// callee-saved registers across a call and walked from there.
func (c *checker) aliasSpan(dest, src Register) {
	if dest.Class == ClassX && src.Class == ClassX {
		if fact, isSpan := c.spans[src.Num]; isSpan {
			c.spans[dest.Num] = fact.copy()
		}
		if extent, isRegion := c.regions[src.Num]; isRegion {
			c.regions[dest.Num] = extent
		}
		return
	}
	if (dest.Class == ClassW || dest.Class == ClassX) && dest.Class == src.Class {
		// A copy of a register holding a constant holds it (the length
		// register of a fixed-size subslice copied into a callee-saved home).
		if k, isConst := c.constFacts[src.Num]; isConst {
			c.constFacts[dest.Num] = k
		}
	}
	if dest.Class == ClassW && src.Class == ClassW {
		for _, fact := range c.spans {
			if fact.holdsLen(src.Num) {
				fact.lenRegs[dest.Num] = true
			}
		}
		// A copy of a guarded index is guarded alike (the native backend
		// reads a variable into a scratch before indexing with it).
		if fact, has := c.idxFacts[src.Num]; has {
			c.idxFacts[dest.Num] = fact
		}
	}
}

func (c *checker) moveSP(instr Instruction, delta int64) {
	if c.fn.Frame == 0 {
		c.errorf(instr.Line, "sp moves without a declared frame: add `frame N`")
		return
	}
	if delta%16 != 0 {
		c.errorf(instr.Line, "sp must stay 16-byte aligned (moved by %d)", delta)
	}
	c.disp += delta
	if c.disp < 0 || c.disp > c.fn.Frame {
		c.errorf(instr.Line, "sp displacement %d leaves the declared %d-byte frame", c.disp, c.fn.Frame)
	}
}

// memoryAccess bounds every access against the declared frame using the
// static sp displacement. Effective address relative to entry sp:
// -disp + offset (after a pre-index update); the access [addr, addr+size)
// must lie within [-frame, 0).
func (c *checker) memoryAccess(instr Instruction, matched form) {
	mem, _ := instr.Operands[len(instr.Operands)-1].(Memory)
	regs := registerOperands(instr.Operands[:len(instr.Operands)-1])
	if isAtomic(instr.Mnemonic) || isExclusiveStore(instr.Mnemonic) {
		c.atomicAccess(instr, matched, mem, regs)
		return
	}
	isStore := isStoreMnemonic(instr.Mnemonic)
	if isStore && (mem.Base.Class != ClassSP || mem.Index != nil) {
		// A store the checker cannot place by slot address — through a
		// span, a region, a frame array, or a global — may reach a frame
		// slot (a span over an owned array aliases the frame), so every
		// slot fact goes.
		c.slotIdx = map[int64]idxFact{}
		c.loadedFrom = map[int]int64{}
	}
	for _, reg := range regs {
		if isStore || isPrefetch(instr.Mnemonic) {
			c.read(instr, reg)
		}
	}
	if isPrefetch(instr.Mnemonic) {
		regs = nil // a hint: its registers are read, none written
	}
	if mem.Base.Class == ClassX {
		if fact, isSpan := c.spans[mem.Base.Num]; isSpan {
			c.spanAccess(instr, matched, mem, fact, regs, isStore)
			return
		}
		if addr, isFrame := c.frameAddrs[mem.Base.Num]; isFrame {
			c.frameArrayAccess(instr, matched, mem, addr, regs, isStore)
			return
		}
		if extent, isRegion := c.regions[mem.Base.Num]; isRegion {
			c.regionAccess(instr, matched, mem, extent, regs, isStore)
			return
		}
		if name, isGlobal := c.globalAddrs[mem.Base.Num]; isGlobal {
			c.globalAccess(instr, matched, mem, name, regs, isStore)
			return
		}
	}
	if mem.Base.Class != ClassSP {
		c.errorf(instr.Line, "memory operands go through the declared sp frame or a bound span base; %s is neither", mem.Base.Text)
		return
	}
	if mem.Index != nil {
		c.errorf(instr.Line, "%s: register-offset addressing walks a span, not the frame", instr.Mnemonic)
		return
	}
	if c.fn.Frame == 0 {
		c.errorf(instr.Line, "memory access without a declared frame: add `frame N`")
		return
	}
	size := accessBytes(instr.Mnemonic, matched[0])
	if len(regs) > 0 && regs[0].Class == ClassV {
		size = memorySizeReg(instr.Mnemonic, regs[0])
		if isStructureAccess(instr.Mnemonic) {
			size *= int64(len(regs))
		}
	}
	var slotBase int64
	switch mem.Mode {
	case MemPreIndex:
		c.moveSP(instr, -mem.Offset)
		c.checkAccess(instr, 0, size)
		slotBase = -c.disp
	case MemPostIndex:
		c.checkAccess(instr, 0, size)
		slotBase = -c.disp
		c.moveSP(instr, -mem.Offset)
	default:
		if c.incomingRead(instr, mem, regs, size, isStore) {
			return
		}
		c.checkAccess(instr, mem.Offset, size)
		slotBase = -c.disp + mem.Offset
	}
	if len(regs) == 0 {
		return // prfm: a bounds-checked hint with no register
	}
	width := size / int64(len(regs))
	if isStore {
		// Saving a still-untouched callee-saved register records its slot
		// (x19–x30 whole, d8–d15 as their d view).
		for i, reg := range regs {
			if state := c.calleeSavedState(reg); state != nil && !state.written && !state.saved {
				state.saved = true
				state.slot = slotBase + int64(i)*width
			}
		}
		// The slot takes the stored value's index fact, and loses any it
		// held (slotIdx): a guarded index spilled to its home is still
		// guarded when it is loaded back.
		c.storeSlotFacts(slotBase, size, regs, width)
		return
	}
	for i, reg := range regs {
		c.write(instr, reg)
		// A 4-byte load of a slot whose value a guard bounded carries the
		// bound (Oak.Assembler.guard_through_slot): the same value.
		if width == 4 && reg.Class == ClassW {
			addr := slotBase + int64(i)*width
			if fact, held := c.slotIdx[addr]; held {
				c.idxFacts[reg.Num] = fact
			}
			c.loadedFrom[reg.Num] = addr
		}
		// Loading a callee-saved register back from its own slot restores it.
		if state := c.calleeSavedState(reg); state != nil && state.saved && state.slot == slotBase+int64(i)*width {
			state.restored = true
		}
	}
}

// calleeSavedState is the save/restore obligation a register carries: x19–x30,
// or v8–v15 accessed as its 64-bit d view; nil otherwise.
func (c *checker) calleeSavedState(reg Register) *savedState {
	switch {
	case reg.Class == ClassX:
		return c.calleeSaved[reg.Num]
	case reg.Class == ClassV && reg.Vec == "d":
		return c.calleeSavedV[reg.Num]
	}
	return nil
}

// regionAccess admits memory through a register addressing a bounded
// extent — a record argument beyond 16 bytes (the caller's copy, read-only)
// or the indirect result area in x8 (writable): `[xN, #off]` with the whole
// access inside the extent, naturally aligned, never moved or indexed.
func (c *checker) regionAccess(instr Instruction, matched form, mem Memory, extent region, regs []Register, isStore bool) {
	if mem.Mode != MemOffset {
		c.errorf(instr.Line, "%s: a record's memory is never moved; pre/post-index addressing is refused on %s", instr.Mnemonic, mem.Base.Text)
		return
	}
	if isStore && !extent.writable {
		c.errorf(instr.Line, "%s through %s: a record argument is the caller's read-only copy", instr.Mnemonic, mem.Base.Text)
		return
	}
	size := accessBytes(instr.Mnemonic, matched[0])
	if len(regs) > 0 {
		size = memorySizeReg(instr.Mnemonic, regs[0]) // pairs already count both registers
	}
	if mem.Index != nil {
		// An array inside the region, walked by a guarded element index:
		// `[xR, wJ, uxtw #t]` with wJ < K' and K'·2^t inside the region.
		// A selected direct-u64 field is bounded by its own declaration;
		// later fields in the containing record add no array elements.
		extent = narrowRecordArrayRegion(c.fn.Composites, extent)
		index := *mem.Index
		c.read(instr, index)
		if index.Class != ClassW || mem.Extend != "" && mem.Extend != "uxtw" {
			c.errorf(instr.Line, "%s: a record's array is indexed by a 32-bit element index, `[base, wI, uxtw #s]`; %s is not one", instr.Mnemonic, index.Text)
			return
		}
		if int64(1)<<uint(mem.Shift) != size {
			c.errorf(instr.Line, "%s: indexed access must move by whole elements: a %d-byte access needs `uxtw #%d`", instr.Mnemonic, size, log2(size))
			return
		}
		bound, guarded := c.idxFacts[index.Num]
		if !guarded || bound.boundReg >= 0 || !regionAdmits(extent, isStore, 0, size, &bound) {
			if proof, proven := c.provenIndexBound(instr, mem, index, extent.size/size, extent.source, guarded); proven {
				bound, guarded = proof, true
			}
		}
		if !guarded || bound.boundReg >= 0 {
			c.errorf(instr.Line, "%s indexed by %s without a dominating constant index guard: `cmp %s, #K` then `b.hs <exit>` bounds the array's index", instr.Mnemonic, index.Text, index.Text)
			return
		}
		if !regionAdmits(extent, isStore, 0, size, &bound) {
			c.errorf(instr.Line, "%s: the guard admits %d elements of %d bytes, past the %d bytes addressed by %s", instr.Mnemonic, bound.bound, size, extent.size, mem.Base.Text)
			return
		}
		if !isStore {
			for _, reg := range regs {
				c.write(instr, reg)
			}
		}
		return
	}
	if !regionAdmits(extent, isStore, mem.Offset, size, nil) {
		c.errorf(instr.Line, "%s touches record bytes [%d, %d) through %s, outside its %d bytes", instr.Mnemonic, mem.Offset, mem.Offset+size, mem.Base.Text, extent.size)
		return
	}
	if unit := size / int64(max(1, len(regs))); unit <= 8 && mem.Offset%unit != 0 {
		c.errorf(instr.Line, "%s: offset %d is not aligned to the %d-byte access", instr.Mnemonic, mem.Offset, unit)
	}
	if !isStore {
		for _, reg := range regs {
			c.write(instr, reg)
		}
	}
}

// frameArrayAccess admits memory through a register holding a frame address
// (`add xN, sp, #imm`): `[xN, #off]` must lie inside the declared frame, and
// `[xN, wI, uxtw #s]` needs a dominating constant index guard (`cmp wI, #K`
// then `b.hs <exit>`) with the K whole elements inside the frame — the
// owned array in the frame, bounds-checked like an Oak index.
func (c *checker) frameArrayAccess(instr Instruction, matched form, mem Memory, base int64, regs []Register, isStore bool) {
	if mem.Mode != MemOffset {
		c.errorf(instr.Line, "%s: a frame address is never moved; pre/post-index addressing is refused on %s", instr.Mnemonic, mem.Base.Text)
		return
	}
	size := accessBytes(instr.Mnemonic, matched[0])
	if len(regs) > 0 && regs[0].Class == ClassV {
		size = memorySizeReg(instr.Mnemonic, regs[0])
	}
	if mem.Index == nil {
		if !frameArrayAdmits(c.fn.Frame, base, mem.Offset, size, nil) {
			c.errorf(instr.Line, "%s touches [%d, %d) relative to entry sp through %s, outside the declared %d-byte frame", instr.Mnemonic, base+mem.Offset, base+mem.Offset+size, mem.Base.Text, c.fn.Frame)
			return
		}
	} else {
		index := *mem.Index
		c.read(instr, index)
		if index.Class != ClassW || mem.Extend != "" && mem.Extend != "uxtw" {
			c.errorf(instr.Line, "%s: a frame array is indexed by a 32-bit element index, `[base, wI, uxtw #s]`; %s is not one", instr.Mnemonic, index.Text)
			return
		}
		if int64(1)<<uint(mem.Shift) != size {
			c.errorf(instr.Line, "%s: indexed access must move by whole elements: a %d-byte access needs `uxtw #%d`", instr.Mnemonic, size, log2(size))
			return
		}
		bound, guarded := c.idxFacts[index.Num]
		admitted := guarded && bound.boundReg < 0 && frameArrayAdmits(c.fn.Frame, base, 0, size, &bound)
		if !admitted && base >= 0 && size > 0 && base <= c.fn.Frame {
			if proof, proven := c.provenIndexBound(instr, mem, index, (c.fn.Frame-base)/size, "", guarded); proven {
				bound, guarded = proof, true
			}
		}
		if !guarded || bound.boundReg >= 0 {
			c.errorf(instr.Line, "%s indexed by %s without a dominating constant index guard: `cmp %s, #K` then `b.hs <exit>` bounds the frame array's index", instr.Mnemonic, index.Text, index.Text)
			return
		}
		if !frameArrayAdmits(c.fn.Frame, base, 0, size, &bound) {
			c.errorf(instr.Line, "%s: the guard admits %d elements of %d bytes at %d relative to entry sp, past the declared %d-byte frame", instr.Mnemonic, bound.bound, size, base, c.fn.Frame)
			return
		}
	}
	if !isStore {
		for _, reg := range regs {
			c.write(instr, reg)
		}
	}
}

// systemRegister checks a named system register against Arm's SysReg
// release: it must exist and admit the access direction. The
// `S<op0>_<op1>_<Cn>_<Cm>_<op2>` spelling names any encoding.
func (c *checker) systemRegister(instr Instruction, name string, read bool) {
	lower := strings.ToLower(name)
	if strings.HasPrefix(lower, "s") && strings.Count(lower, "_") == 4 {
		return
	}
	enc, known := systemRegisterEncodings[lower]
	if !known {
		c.errorf(instr.Line, "%s: %s is not a system register Arm's SysReg release names (spell an implementation-defined one S<op0>_<op1>_<Cn>_<Cm>_<op2>)", instr.Mnemonic, name)
		return
	}
	if read && !enc.Read {
		c.errorf(instr.Line, "mrs: %s is not readable", name)
	}
	if !read && !enc.Write {
		c.errorf(instr.Line, "msr: %s is not writable", name)
	}
}

// isStoreMnemonic: the instructions whose register operands are sources
// written to memory (a view refuses them; the executor never treats their
// register as written).
func isStoreMnemonic(mnemonic string) bool {
	switch mnemonic {
	case "str", "stp", "strb", "strh", "stur", "sturb", "sturh", "stlr", "stlrb", "stlrh", "stlur", "stlurb", "stlurh",
		"stnp", "sttr", "sttrb", "sttrh", "stllr", "stllrb", "stllrh":
		return true
	}
	return false
}

// isExclusiveStore: stxr/stlxr and their b/h forms — a status register
// written, a value read, a store through the base.
func isExclusiveStore(mnemonic string) bool {
	switch mnemonic {
	case "stxr", "stlxr", "stxrb", "stlxrb", "stxrh", "stlxrh", "stxp", "stlxp":
		return true
	}
	return false
}

// atomicAccess checks an exclusive store or an LSE atomic through a span:
// the base must be a guarded, writable span (every atomic may store), the
// access one element; the roles of the register operands depend on the
// operation — stxr writes its status register and reads the value, cas
// reads both and writes the compare register, the others read the source
// and write the destination.
func (c *checker) atomicAccess(instr Instruction, matched form, mem Memory, regs []Register) {
	if mem.Base.Class != ClassX {
		c.errorf(instr.Line, "%s: atomics address a span base, not the frame", instr.Mnemonic)
		return
	}
	fact, isSpan := c.spans[mem.Base.Num]
	extent, isRegion := c.regions[mem.Base.Num]
	if !isSpan && !isRegion {
		c.errorf(instr.Line, "%s through %s, which is not a bound span base or an element of one", instr.Mnemonic, mem.Base.Text)
		return
	}
	if (isSpan && !fact.writable) || (isRegion && !extent.writable) {
		c.errorf(instr.Line, "%s through %s: the parameter is a read-only view ([]T); atomics need a span ([*]T)", instr.Mnemonic, mem.Base.Text)
		return
	}
	var reads, writes []Register
	switch {
	case isExclusiveStore(instr.Mnemonic):
		writes, reads = regs[:1], regs[1:]
	case atomicBase(instr.Mnemonic) == "casp":
		reads, writes = regs, regs[:2]
	case atomicBase(instr.Mnemonic) == "cas":
		reads, writes = regs, regs[:1]
	case strings.HasPrefix(atomicBase(instr.Mnemonic), "st"):
		reads = regs // the result is discarded
	default:
		reads, writes = regs[:1], regs[1:]
	}
	for _, reg := range reads {
		c.read(instr, reg)
	}
	// The access is one element (or pair) at the base, sized by the value
	// registers (no offset form for atomics). An element region — a span
	// element's address, or a cell inside it (`add xE, xB, wI, uxtw #s`,
	// then `add xC, xE, #off`) — is the native backend's spelling of a
	// cell reached by storage path (docs/spec/65-machine-memory.md
	// section 1); its bytes were proven inside the span when the region
	// was derived.
	if isRegion {
		c.regionAccess(instr, matched, mem, extent, reads, true)
	} else {
		c.spanAccess(instr, matched, mem, fact, reads, true)
	}
	for _, reg := range writes {
		c.write(instr, reg)
	}
}

func lastRegister(operands []Operand) (Register, bool) {
	for i := len(operands) - 1; i >= 0; i-- {
		if reg, ok := operands[i].(Register); ok {
			return reg, true
		}
	}
	return Register{}, false
}

// recordIdxFact records an index guard on a register and, when the
// register holds a frame slot's value unchanged since its load
// (loadedFrom), on the slot as well: the next load of that slot reads the
// same value, so the guard bounds it too
// (Oak.Assembler.guard_through_slot).
func (c *checker) recordIdxFact(reg int, fact idxFact) {
	c.idxFacts[reg] = fact
	if addr, fromSlot := c.loadedFrom[reg]; fromSlot {
		c.slotIdx[addr] = fact
	}
}

// storeSlotFacts records what a frame store leaves in its slots: the
// stored value's index fact on a 4-byte w store, and nothing on any slot
// the store overlaps otherwise.
func (c *checker) storeSlotFacts(slotBase, size int64, regs []Register, width int64) {
	for addr := range c.slotIdx {
		if addr+4 > slotBase && addr < slotBase+size {
			delete(c.slotIdx, addr)
		}
	}
	for reg, addr := range c.loadedFrom {
		if addr+4 > slotBase && addr < slotBase+size {
			delete(c.loadedFrom, reg)
		}
	}
	if width != 4 {
		return
	}
	for i, reg := range regs {
		if reg.Class != ClassW {
			continue
		}
		if fact, guarded := c.idxFacts[reg.Num]; guarded {
			c.slotIdx[slotBase+int64(i)*width] = fact
		}
	}
}

// clobberCallerSaved: after a call or an exception, x0–x17, v0–v7, and the
// flags belong to the callee.
func (c *checker) clobberCallerSaved() {
	// The guards a call preserves, read while the length copies in x0–x17
	// still name their spans (calleeSavedGuards rebinds through them).
	parkedIdx, parkedSlack, parkedMins := c.calleeSavedGuards()
	for num := 0; num <= 17; num++ {
		if !c.bound[num] || num == 0 {
			delete(c.written, num)
		}
		// A span parked in x0–x17 does not survive the callee.
		c.forgetRegisterFacts(num)
	}
	// The callee owns every vector register but d8–d15's low halves; a
	// value kept in v16–v31 across the call must be reloaded before it is
	// read (docs/spec/94-assembler.md §9.ao).
	for num := 0; num <= 31; num++ {
		if !calleeSavedVector(num) {
			delete(c.writtenV, num)
		}
	}
	// The call's result: x0 for an integer (x1 too for a record of two
	// chunks), v0 for a floating-point one — the checker does not see the
	// callee's signature; each is readable.
	c.written[0] = true
	c.written[1] = true
	c.writtenV[0] = true
	c.flagsValid = false
	// A frame address parked in a callee-saved register survives the
	// call: the callee preserves the register and cannot touch this frame,
	// and a later write to the register forgets the address as always.
	parked := map[int]int64{}
	parkedConsts := map[int]int64{}
	for reg, addr := range c.frameAddrs {
		if calleeSavedRegister(reg) && reg != 30 {
			parked[reg] = addr
		}
	}
	for reg, k := range c.constFacts {
		if calleeSavedRegister(reg) && reg != 30 {
			parkedConsts[reg] = k
		}
	}
	c.forgetGuards()
	for reg, addr := range parked {
		c.frameAddrs[reg] = addr
	}
	for reg, k := range parkedConsts {
		c.constFacts[reg] = k
	}
	c.restoreGuards(parkedIdx, parkedSlack, parkedMins)
}

// calleeSavedGuards collects the guard facts a call preserves: an index
// guard whose index register and bound register (or immediate bound) are
// callee-saved, a slack register wT = len - K with wT and the length in
// callee-saved registers, and a proven minimum of a span whose every
// length register is callee-saved. The callee preserves x19–x28 under
// AAPCS64 (every Oak callee's save and restore of them is checked), so
// the registers hold their values across the call and what the guard says
// of them still holds (Oak.SpanAlias.idxMeans_preserved); the span's
// length is a fact about memory the guard does not depend on the callee
// leaving alone, only its register copies, which are the ones kept.
func (c *checker) calleeSavedGuards() (idx map[int]idxFact, slack map[int]slackFact, mins map[int]int64) {
	kept := func(reg int) bool { return reg >= 19 && reg <= 28 }
	// survivingLen finds a callee-saved register holding the length the
	// bound register holds: the guard says wI < len (or wI + K <= len), a
	// fact about the span's length, which any register still holding it
	// after the call names as well — the length copied into a callee-saved
	// register for exactly this purpose.
	survivingLen := func(bound int) (int, bool) {
		if kept(bound) {
			return bound, true
		}
		for _, fact := range c.spans {
			if !fact.holdsLen(bound) {
				continue
			}
			best := -1
			for reg := range fact.lenRegs {
				if kept(reg) && (best < 0 || reg < best) {
					best = reg
				}
			}
			if best >= 0 {
				return best, true
			}
		}
		return -1, false
	}
	// spanOfLen names the one span the bound register measures, when there
	// is exactly one: a fact about that length is a fact about that span,
	// and a callee-saved base still names it after the call even when no
	// register holds the length any more (Oak.Assembler.slack_survives_len).
	spanOfLen := func(bound int) (int, bool) {
		base, found := -1, false
		for candidate, fact := range c.spans {
			if !fact.holdsLen(bound) {
				continue
			}
			if found {
				return -1, false // two spans: the fact names no single length
			}
			base, found = candidate, true
		}
		return base, found
	}
	idx = map[int]idxFact{}
	for reg, fact := range c.idxFacts {
		if !kept(reg) {
			continue
		}
		if fact.boundReg < 0 {
			// An immediate bound, or a bound already re-keyed to a span,
			// which survives with the span itself.
			if fact.boundReg != lenOfSpan || kept(fact.spanBase) {
				idx[reg] = fact
			}
			continue
		}
		if bound, ok := survivingLen(fact.boundReg); ok {
			fact.boundReg = bound
			idx[reg] = fact
			continue
		}
		if base, ok := spanOfLen(fact.boundReg); ok && kept(base) {
			fact.boundReg, fact.spanBase = lenOfSpan, base
			idx[reg] = fact
		}
	}
	slack = map[int]slackFact{}
	for reg, fact := range c.slackFacts {
		if !kept(reg) {
			continue
		}
		if length, ok := survivingLen(fact.len); ok {
			fact.len = length
			slack[reg] = fact
		}
	}
	// A proven minimum is a fact about the span's length, which no call
	// changes; it stays with every span that survives the call (a base
	// parked in a callee-saved register).
	mins = map[int]int64{}
	for base, fact := range c.spans {
		if fact.hasMin && kept(base) {
			mins[base] = fact.minLen
		}
	}
	return idx, slack, mins
}

// restoreGuards reinstates the facts calleeSavedGuards kept, on the spans
// that still exist.
func (c *checker) restoreGuards(idx map[int]idxFact, slack map[int]slackFact, mins map[int]int64) {
	for reg, fact := range idx {
		c.idxFacts[reg] = fact
	}
	for reg, fact := range slack {
		c.slackFacts[reg] = fact
	}
	for base, minLen := range mins {
		if fact, has := c.spans[base]; has {
			fact.hasMin = true
			fact.minLen = minLen
		}
	}
}

// indirectCall is `blr xN`: a call to an unknown Oak-visible target.
func (c *checker) indirectCall(instr Instruction) {
	if !c.clobbered[30] {
		c.errorf(instr.Line, "blr writes the link register: declare `clobber x30`")
	}
	if lr := c.calleeSaved[30]; lr != nil {
		if !c.never && !lr.saved {
			c.errorf(instr.Line, "blr in a returning function before saving the link register")
		}
		lr.written = true
		lr.restored = false
	}
	c.clobberCallerSaved()
}

// spanAccess admits [base, #off] on a bound span only under a dominating
// length guard: with len >= N established, the access [off, off+size) must
// lie inside the N*elem bytes the guard proves (Oak.Assembler.span_access).
func (c *checker) spanAccess(instr Instruction, matched form, mem Memory, fact *spanFact, regs []Register, isStore bool) {
	if mem.Mode != MemOffset {
		c.errorf(instr.Line, "%s: a span base is never moved; pre/post-index addressing is refused on %s", instr.Mnemonic, mem.Base.Text)
		return
	}
	if isStore && !fact.writable {
		c.errorf(instr.Line, "%s through %s: the parameter is a read-only view ([]T); stores need a span ([*]T)", instr.Mnemonic, mem.Base.Text)
		return
	}
	size := accessBytes(instr.Mnemonic, matched[0])
	if len(regs) > 0 {
		size = memorySizeReg(instr.Mnemonic, regs[0])
		if isStructureAccess(instr.Mnemonic) {
			size *= int64(len(regs))
		}
	}
	if mem.Index != nil {
		c.indexedSpanAccess(instr, mem, fact, size, regs, isStore)
		return
	}
	if mem.Offset < 0 {
		c.errorf(instr.Line, "%s: negative offset %d reaches before the span", instr.Mnemonic, mem.Offset)
		return
	}
	if !fact.hasMin {
		c.errorf(instr.Line, "%s through %s without a dominating bounds guard: `cmp w%d, #N` then `b.lo <fail>` proves len >= N for the fall-through path", instr.Mnemonic, mem.Base.Text, fact.lenReg)
		return
	}
	if mem.Offset+size > fact.elem*fact.minLen {
		c.errorf(instr.Line, "%s touches span bytes [%d, %d) but the guard proves only %d elements (%d bytes)", instr.Mnemonic, mem.Offset, mem.Offset+size, fact.minLen, fact.elem*fact.minLen)
		return
	}
	if mem.Offset%size != 0 && size <= 8 {
		c.errorf(instr.Line, "%s: offset %d is not aligned to the %d-byte access", instr.Mnemonic, mem.Offset, size)
	}
	if !isStore {
		for _, reg := range regs {
			c.write(instr, reg)
		}
	}
}

// indexedSpanAccess admits [base, wI, uxtw #s] on a bound span: the access
// is one whole element (1<<s == size == elem) at element index wI, and a
// dominating guard proved wI below the span's length — directly (`cmp wI,
// wL; b.hs`) or through a constant the length guard covers (`cmp wI, #K;
// b.hs` with len >= K established). Then (wI+1)*elem <= elem*len
// (Oak.Assembler.index_access).
func (c *checker) indexedSpanAccess(instr Instruction, mem Memory, fact *spanFact, size int64, regs []Register, isStore bool) {
	index := *mem.Index
	c.read(instr, index)
	if index.Class != ClassW || mem.Extend != "" && mem.Extend != "uxtw" {
		c.errorf(instr.Line, "%s: a span is walked by a 32-bit element index, `[base, wI, uxtw #s]`; %s is not one", instr.Mnemonic, index.Text)
		return
	}
	bound, guarded := c.idxFacts[index.Num]
	if (!guarded || !bound.slack) && fact.hasMin && fact.elem > 0 {
		if proof, proven := c.provenIndexBound(instr, mem, index, fact.minLen, "", guarded); proven {
			bound, guarded = proof, true
		}
	}
	if guarded && bound.slack && size > fact.elem && size%fact.elem == 0 && int64(1)<<uint(mem.Shift) == fact.elem {
		// A vector access of size/elem elements at wI under wI + K <= len,
		// K >= that many elements and len >= K (so the slack subtraction did
		// not wrap): the whole access lies inside the span.
		lanes := size / fact.elem
		switch {
		case bound.boundReg == lenOfSpan && bound.spanBase != mem.Base.Num:
			c.errorf(instr.Line, "%s: %s is guarded against the length of the span at x%d, not the one this access goes through", instr.Mnemonic, index.Text, bound.spanBase)
			return
		case bound.boundReg != lenOfSpan && (bound.boundReg < 0 || !c.boundsLen(fact, bound.boundReg)):
			c.errorf(instr.Line, "%s: %s is guarded against w%d, which is not this span's length register (w%d)", instr.Mnemonic, index.Text, bound.boundReg, fact.lenReg)
			return
		case bound.bound < lanes:
			c.errorf(instr.Line, "%s: the guard leaves %d elements after %s but the access reads %d", instr.Mnemonic, bound.bound, index.Text, lanes)
			return
		case !fact.hasMin || fact.minLen < bound.need:
			c.errorf(instr.Line, "%s: the slack guard needs len >= %d proven first (`cmp w%d, #%d; b.lo <trap>`)", instr.Mnemonic, bound.need, fact.lenReg, bound.need)
			return
		}
		if !isStore {
			for _, reg := range regs {
				c.write(instr, reg)
			}
		}
		return
	}
	if size != fact.elem || int64(1)<<uint(mem.Shift) != size {
		c.errorf(instr.Line, "%s: indexed access must move by whole elements: a %d-byte access over %d-byte elements needs `uxtw #%d` and a matching register width", instr.Mnemonic, size, fact.elem, log2(fact.elem))
		return
	}
	switch {
	case !guarded:
		c.errorf(instr.Line, "%s indexed by %s without a dominating index guard: `cmp %s, w%d` then `b.hs <exit>` proves the index below the span's length for the fall-through path", instr.Mnemonic, index.Text, index.Text, fact.lenReg)
		return
	case bound.boundReg == lenOfSpan && bound.spanBase != mem.Base.Num:
		// The fact names another span's length; this access goes through a
		// different base, so it proves nothing here.
		c.errorf(instr.Line, "%s: %s is guarded against the length of the span at x%d, not the one this access goes through", instr.Mnemonic, index.Text, bound.spanBase)
		return
	case bound.slack && bound.need > 0 && bound.boundReg == lenOfSpan && (!fact.hasMin || fact.minLen < bound.need):
		// The same side condition as below, restated for a fact whose
		// length register is gone: the subtraction that made the slack
		// register wrapped unless the span's minimum covers it
		// (Oak.Assembler.slack_survives_len).
		c.errorf(instr.Line, "%s: the slack guard needs len >= %d proven first (`cmp wL, #%d; b.lo <trap>`)", instr.Mnemonic, bound.need, bound.need)
		return
	case bound.boundReg == lenOfSpan:
		// index < len, or wI + K <= len with the minimum established
		// above: the span the fact names is the one being accessed.
	case bound.slack && bound.need > 0 && bound.boundReg >= 0 && c.boundsLen(fact, bound.boundReg) && (!fact.hasMin || fact.minLen < bound.need):
		// The slack fact wI + K <= len is exact only under len >= K: the
		// subtraction that made the slack register may have wrapped.
		c.errorf(instr.Line, "%s: the slack guard needs len >= %d proven first (`cmp w%d, #%d; b.lo <trap>`)", instr.Mnemonic, bound.need, fact.lenReg, bound.need)
		return
	case bound.boundReg >= 0 && c.boundsLen(fact, bound.boundReg):
		// index < len: in bounds (under a slack fact, wI + K <= len with
		// K >= 1 and len >= K established above).
	case bound.boundReg < 0 && fact.hasMin && bound.bound <= fact.minLen:
		// index < K <= len.
	case bound.boundReg < 0:
		c.errorf(instr.Line, "%s: the guard proves %s < %d but the span's proven minimum length is %d", instr.Mnemonic, index.Text, bound.bound, fact.minLen)
		return
	default:
		c.errorf(instr.Line, "%s: %s is guarded against w%d, which is not this span's length register (w%d)", instr.Mnemonic, index.Text, bound.boundReg, fact.lenReg)
		return
	}
	if !isStore {
		for _, reg := range regs {
			c.write(instr, reg)
		}
	}
}

// provenIndexBound reads the typechecker's proof for this operand, and is
// consulted even when the checker already holds a fact of its own, so that
// a bound derived from the machine code never displaces a stronger one
// proved upstream (docs/spec/94-assembler.md §7). Measured the hard way:
// a new fact rule gave a scaled table index a bound of its own, the proof
// stopped being read because a fact was present, and three binary searches
// kept a guard they had been eliding.
//
// The caller consults it exactly when its own fact does not admit the
// access, so a fact that happens to be present can never cost an
// admission. Being present is not enough: the rule that exposed this gave
// the index a slack fact bounded by a register, which the array paths
// cannot use at all.
//
// When the checker has its own fact the lookup is speculative, so a
// malformed reference reports nothing here and is left to the path that
// has no fact to fall back on.
func (c *checker) provenIndexBound(instr Instruction, mem Memory, index Register, capacity int64, source string, speculative bool) (idxFact, bool) {
	before := len(c.errors)
	proof, proven := c.checkedIndexBound(instr, mem, index, capacity, source)
	if !proven && speculative {
		c.errors = c.errors[:before]
	}
	return proof, proven
}

// checkedIndexBound resolves an instruction-local index-in-extent reference.
// The source proposition comes from checkedFacts, supplied independently of
// the lowered function. The lowered reference must name the exact indexed
// memory operand and a positive extent no larger than the concrete machine
// region. A static source extent must agree exactly. A dynamic source extent
// is admitted only when the Oak body independently maps the proof's local
// container to the exact constant-data symbol carried by the machine region.
func (c *checker) checkedIndexBound(instr Instruction, mem Memory, index Register, capacity int64, source string) (idxFact, bool) {
	if len(instr.CheckedFacts) == 0 || len(c.checkedFacts) == 0 || capacity <= 0 {
		return idxFact{}, false
	}
	operand := -1
	for position, raw := range instr.Operands {
		candidate, ok := raw.(Memory)
		if !ok || candidate.Index == nil || mem.Index == nil {
			continue
		}
		if candidate.Base.Class == mem.Base.Class && candidate.Base.Num == mem.Base.Num && candidate.Index.Class == index.Class && candidate.Index.Num == index.Num && candidate.Shift == mem.Shift && candidate.Extend == mem.Extend && candidate.Offset == mem.Offset && candidate.Mode == mem.Mode {
			operand = position
			break
		}
	}
	if operand < 0 {
		return idxFact{}, false
	}
	for _, reference := range instr.CheckedFacts {
		if reference.Operand != operand {
			continue
		}
		proof, authorized := c.checkedFacts[reference.ID]
		switch {
		case !authorized:
			c.errorf(instr.Line, "%s: checked fact %q has no typechecker authority", instr.Mnemonic, reference.ID)
		case reference.Kind != "index-in-extent" || proof.Proposition != reference.Kind:
			c.errorf(instr.Line, "%s: checked fact %q has proposition %q, not index-in-extent", instr.Mnemonic, reference.ID, proof.Proposition)
		case reference.Container == "" || reference.Container != proof.Container:
			c.errorf(instr.Line, "%s: checked fact %q maps container %q, typechecker proved %q", instr.Mnemonic, reference.ID, reference.Container, proof.Container)
		case reference.Extent <= 0 || reference.Extent > capacity:
			c.errorf(instr.Line, "%s: checked fact %q maps %d elements into a machine region of %d", instr.Mnemonic, reference.ID, reference.Extent, capacity)
		case proof.Extent >= 0 && proof.Extent != reference.Extent:
			c.errorf(instr.Line, "%s: checked fact %q maps extent %d, typechecker proved fixed extent %d", instr.Mnemonic, reference.ID, reference.Extent, proof.Extent)
		case proof.Extent < 0 && (source == "" || c.semanticTables[proof.Container] == "" || c.semanticTables[proof.Container] != source):
			c.errorf(instr.Line, "%s: checked fact %q has dynamic container %q, which the Oak body does not map uniquely to machine region %q", instr.Mnemonic, reference.ID, proof.Container, source)
		default:
			return idxFact{boundReg: -1, bound: reference.Extent}, true
		}
		return idxFact{}, false
	}
	return idxFact{}, false
}

func log2(n int64) int {
	shift := 0
	for n > 1 {
		n >>= 1
		shift++
	}
	return shift
}

func (c *checker) checkAccess(instr Instruction, offset, size int64) {
	addr := -c.disp + offset
	if addr < -c.fn.Frame || addr+size > 0 {
		c.errorf(instr.Line, "%s touches [%d, %d) relative to entry sp, outside the declared %d-byte frame [-%d, 0)", instr.Mnemonic, addr, addr+size, c.fn.Frame, c.fn.Frame)
	}
	if offset%size != 0 && size <= 8 {
		c.errorf(instr.Line, "%s: offset %d is not aligned to the %d-byte access", instr.Mnemonic, offset, size)
	}
}

func (c *checker) branch(instr Instruction, unconditional bool) bool {
	target := instr.Operands[len(instr.Operands)-1].(Symbol).Name // b/b.cond: the only operand; cbz/tbz: the last
	if c.labels[target] {
		c.arrive(target) // the branch-taken predecessor, with the facts held here
		if recorded, seen := c.labelDisp[target]; seen {
			if recorded != c.disp {
				c.errorf(instr.Line, "branch to %s with sp displacement %d, label recorded %d", target, c.disp, recorded)
			}
		} else if expected, pending := c.pendingDisp[target]; pending {
			if expected != c.disp {
				c.errorf(instr.Line, "branch to %s with sp displacement %d, another branch expects %d", target, c.disp, expected)
			}
		} else {
			c.pendingDisp[target] = c.disp
		}
	} else if c.symbols[target] {
		if !c.never {
			c.checkRestoredRegisters(instr)
		}
		if c.disp != 0 {
			c.errorf(instr.Line, "branch to function %s with sp displacement %d: restore the frame first", target, c.disp)
		}
	} else {
		c.errorf(instr.Line, "branch target %s is neither a label in %s nor an Oak-visible function", target, c.fn.Name)
	}
	if unconditional {
		c.unreachable = true
	}
	return unconditional
}

func (c *checker) call(instr Instruction) {
	target := instr.Operands[0].(Symbol).Name
	if !c.symbols[target] {
		c.errorf(instr.Line, "bl target %s is not an Oak-visible function", target)
	}
	// A body may carry a label with its own function's name (enterLabel),
	// and the encoder resolves a name to a label before a symbol: `bl f`
	// beside a label `f` would link into the middle of this body, while
	// this checker and the verifier read the recursive call. Refused
	// (docs/spec/94-assembler.md, "Labels and call targets").
	if c.labels[target] {
		c.errorf(instr.Line, "bl target %s is a label of this body: a call to it would not reach the function", target)
	}
	if !c.clobbered[30] {
		c.errorf(instr.Line, "bl writes the link register: declare `clobber x30`")
	}
	if c.sm || c.za {
		c.errorf(instr.Line, "bl in streaming mode or with the ZA array enabled: Oak functions have no streaming interface — smstop first")
	}
	if lr := c.calleeSaved[30]; lr != nil {
		if !c.never && !lr.saved {
			c.errorf(instr.Line, "bl in a returning function before saving the link register: stp x29, x30 (or str x30) into the frame first")
		}
		lr.written = true
		lr.restored = false
	}
	// The guards a call preserves, read while the length copies in x0–x17
	// still name their spans (calleeSavedGuards rebinds through them).
	parkedIdx, parkedSlack, parkedMins := c.calleeSavedGuards()
	// The callee owns x0–x17, v0–v7, and the flags under AAPCS64.
	for num := 0; num <= 17; num++ {
		if !c.bound[num] || num == 0 {
			delete(c.written, num)
		}
		// A span parked in x0–x17 does not survive the callee.
		c.forgetRegisterFacts(num)
	}
	// The callee owns every vector register but d8–d15's low halves; a
	// value kept in v16–v31 across the call must be reloaded before it is
	// read (docs/spec/94-assembler.md §9.ao).
	for num := 0; num <= 31; num++ {
		if !calleeSavedVector(num) {
			delete(c.writtenV, num)
		}
	}
	// The call's result: x0 for an integer (x1 too for a record of two
	// chunks), v0 for a floating-point one — the checker does not see the
	// callee's signature; each is readable.
	c.written[0] = true
	c.written[1] = true
	c.writtenV[0] = true
	c.flagsValid = false
	// A frame address or a constant is a fact about a register's value,
	// not a guard: the callee preserves x19–x28 under AAPCS64 (every Oak
	// callee's save and restore of them is checked), so a span bound over
	// a frame array and parked there is still addressable after the call,
	// and a loop bound hoisted there still guards.
	parked := map[int]int64{}
	parkedConsts := map[int]int64{}
	for reg, addr := range c.frameAddrs {
		if reg >= 19 && reg <= 28 {
			parked[reg] = addr
		}
	}
	for reg, k := range c.constFacts {
		if reg >= 19 && reg <= 28 {
			parkedConsts[reg] = k
		}
	}
	c.forgetGuards()
	c.frameAddrs = parked
	for reg, k := range parkedConsts {
		c.constFacts[reg] = k
	}
	c.restoreGuards(parkedIdx, parkedSlack, parkedMins)
}

func (c *checker) checkRestoredRegisters(instr Instruction) {
	for num := 19; num <= 30; num++ {
		if state := c.calleeSaved[num]; state.written && !state.restored {
			c.errorf(instr.Line, "%s without restoring callee-saved x%d from its frame slot (ldr/ldp it from the slot it was saved to)", instr.Mnemonic, num)
		}
	}
	for num := 8; num <= 15; num++ {
		if state := c.calleeSavedV[num]; state.written && !state.restored {
			c.errorf(instr.Line, "%s without restoring callee-saved d%d from its frame slot (ldr/ldp its d view from the slot it was saved to)", instr.Mnemonic, num)
		}
	}
}

func (c *checker) ret(instr Instruction) bool {
	if c.never {
		c.errorf(instr.Line, "ret from a function declared never to return")
	}
	if c.disp != 0 {
		c.errorf(instr.Line, "ret with sp displacement %d: the frame must be fully released", c.disp)
	}
	c.checkRestoredRegisters(instr)
	if c.hasResult {
		if c.resultClass == ClassV {
			if !c.writtenV[0] && (!c.boundVector(0) || c.vZeroed) {
				c.errorf(instr.Line, "ret without producing the result in v0")
			}
		} else if !c.written[0] && !c.bound[0] {
			c.errorf(instr.Line, "ret without producing the result in %s0", classPrefix(c.resultClass))
		} else if c.resultRegs == 2 && !c.written[1] && !c.bound[1] {
			c.errorf(instr.Line, "ret without producing the record result's second chunk in x1")
		}
	}
	if c.sm || c.za {
		c.errorf(instr.Line, "ret with streaming mode or the ZA array still enabled: the caller is not streaming — smstop first")
	}
	c.unreachable = true
	return true
}
