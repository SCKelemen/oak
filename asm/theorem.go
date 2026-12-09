package asm

import (
	"fmt"
	"maps"
	"math"
	"math/bits"
	"sort"
	"strconv"
	"strings"
	"sync/atomic"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/typechecker"
)

// The bit-level theorem decider (docs/spec/125-verification.md §3). A
// theorem over fixed-width scalar parameters is a Bool-valued Oak body; the
// verifier already lowers such bodies to its term language (the semantics of
// Oak.AssemblerSemantics, checked against the silicon) and decides bit-level
// equalities by bit-blasting. Deciding a theorem is deciding that its body's
// bit is the constant true: the same lowering, the same blaster, the same
// witness inputs first, and a differing bit read back as a counterexample.

// DecisionKind is the decider's verdict.
type DecisionKind int

const (
	// DecisionProven: the body is true for every assignment of its parameters.
	DecisionProven DecisionKind = iota
	// DecisionRefuted: an assignment makes the body false; Message names it.
	DecisionRefuted
	// DecisionUndecided: the body is outside the lowered subset or the
	// blaster's budget; Message says which.
	DecisionUndecided
)

// Decision is the decider's answer about one theorem.
type Decision struct {
	Kind    DecisionKind
	Message string
	// Order names the variable order that proved the theorem at the bit
	// level (interleaved, blocks, control) and Nodes the diagram's size, so
	// the decision can be replayed by the Oak solver (ExportProblem).
	Order string
	Nodes int
	// Witness is a witness pass's refuting input, by parameter name
	// (witnessRefutation), so a caller can hold the refutation, which
	// reads this lowering's terms, to an evaluation of the program.
	Witness map[string]uint64
}

// loweredTheorem is a theorem in the decider's term language: the claim
// under its hypotheses, the trap obligations, and the parameters with
// their widths.
type loweredTheorem struct {
	claim  *term
	traps  []*term
	names  []string
	widths map[string]int
	// formats says how a counterexample spells each parameter leaf.
	formats map[string]LeafFormat
	// nans records the NaNs the lowering minted for the operations'
	// results, and dependent the terms their parameters reach: an
	// assignment refutes the theorem only when the claim is false there
	// for every such NaN (asm/floats_nan.go).
	nans      *someNaNs
	dependent map[*term]bool
}

// LeafFormat says how a counterexample spells a parameter leaf's bits: as
// a signed value from its width, as an IEEE value, or unsigned.
type LeafFormat struct {
	Width  int
	Signed bool
	Float  bool
}

// FormatLeaf spells the bit pattern v of a leaf as the interpreter would a
// value of its type: a signed leaf from its least value (-2, not
// 4294967294), and a float as Go's strconv.FormatFloat 'x' spelling, which
// is exact (0x1.8p+00 for 1.5, the subnormals normalized), an infinity as
// +Inf or -Inf, and a NaN as NaN(0x...) with its bits, which no spelling
// of the value keeps. The solver written in Oak spells them the same way
// (prove/solver/shell.oak, ap_float).
func FormatLeaf(v uint64, f LeafFormat) string {
	switch {
	case f.Float && (f.Width == 32 || f.Width == 64):
		value := math.Float64frombits(v)
		if f.Width == 32 {
			value = float64(math.Float32frombits(uint32(v)))
		}
		if math.IsNaN(value) {
			return fmt.Sprintf("NaN(0x%0*x)", f.Width/4, v)
		}
		return strconv.FormatFloat(value, 'x', -1, f.Width)
	case f.Signed && f.Width > 0 && f.Width <= 64 && (v>>uint(f.Width-1))&1 != 0:
		return "-" + strconv.FormatUint((^v+1)&mask(f.Width), 10)
	}
	return strconv.FormatUint(v, 10)
}

// TrapRefutation is the detail of a theorem refuted by a trap: "the body
// traps at" the assignment, or "the body traps" for a theorem without
// parameters. A trap of any kind (a shift count at the width, a failed
// assert, a construction outside its predicate, a conversion or a store
// out of range, a zero divisor) refutes the theorem at its input
// (125-verification.md section 3); the solver written in Oak spells the
// same (prove/solver/shell.oak, ap_traps).
func TrapRefutation(assignment string) string {
	if assignment == "" {
		return "the body traps"
	}
	return "the body traps at " + assignment
}

// describeTyped renders an assignment as describeEnv does, each leaf
// spelled by its format (FormatLeaf).
func describeTyped(names []string, env map[string]uint64, formats map[string]LeafFormat) string {
	parts := make([]string, 0, len(names))
	for _, name := range names {
		if quantifierBound(name) {
			continue // a quantifier's binder: the body ranged over it
		}
		if freshNaNParam(name) {
			continue // an operation's NaN: the claim fails for every one
		}
		parts = append(parts, name+"="+FormatLeaf(env[name], formats[name]))
	}
	return strings.Join(parts, ", ")
}

// leafFormats is the theorem's leaf spellings, or none for a nil theorem
// (a native unit's clauses).
func (lowered *loweredTheorem) leafFormats() map[string]LeafFormat {
	if lowered == nil {
		return nil
	}
	return lowered.formats
}

// settled reports the value of a 1-bit root at an assignment when it does
// not depend on which NaN an operation yields there; the evaluation's own
// value when the theorem has no such operation.
func (lowered *loweredTheorem) settled(root *term, env map[string]uint64, concrete uint64) (value uint64, known bool) {
	if !lowered.dependent[root] {
		return concrete, true
	}
	return lowered.nans.settled(root, lowered.dependent, env)
}

// withRoots is the theorem over rewritten roots (asm/wordlevel.go
// simplifyLowered): the same parameters and the same NaNs, with the terms
// the fresh NaN parameters reach marked again, since a rewrite builds new
// terms and a counterexample on them is settled for every NaN as on the
// originals.
func (lowered *loweredTheorem) withRoots(claim *term, traps []*term) *loweredTheorem {
	rewritten := &loweredTheorem{claim: claim, traps: traps, names: lowered.names, widths: lowered.widths, formats: lowered.formats, nans: lowered.nans}
	if lowered.nans != nil && lowered.nans.count > 0 {
		rewritten.dependent = nanDependence(append([]*term{claim}, traps...))
	}
	return rewritten
}

// programNames are the parameters a witness assigns and a counterexample
// names: the theorem's own, without the NaNs of its operations.
func (lowered *loweredTheorem) programNames() []string {
	if len(lowered.dependent) == 0 {
		return lowered.names
	}
	names := make([]string, 0, len(lowered.names))
	for _, name := range lowered.names {
		if !freshNaNParam(name) {
			names = append(names, name)
		}
	}
	return names
}

// nanDependent is the reason a counterexample that depends on an
// operation's NaN does not refute.
const nanDependent = "the claim is false at the assignment the diagrams chose only for some of the NaNs an operation may yield there (docs/spec/20-types.md section 11.3.3: which NaN is the implementation's)"

// assembleTheoremRoots projects a lowered body and its raw trap conditions
// into the roots consumed by the deciders and exporters. The aggregate-tag
// hypothesis guards both sides of the obligation. Raw traps retain their
// supplied lowering-encounter order and multiplicity in a fresh slice.
func assembleTheoremRoots(assume, body *term, rawTraps []*term) (*term, []*term) {
	claim := truncate(body, 1)
	hasAssumption := assume.kind != termConst || assume.value != 1
	if hasAssumption {
		claim = binaryTerm("or", binaryTerm("xor", assume, constTerm(1, 1)), claim)
	}
	traps := make([]*term, 0, len(rawTraps))
	for _, trap := range rawTraps {
		trap = truncate(trap, 1)
		if hasAssumption {
			trap = binaryTerm("and", assume, trap)
		}
		traps = append(traps, trap)
	}
	return claim, traps
}

// Guard is a refinement's construction as the decider sees it
// (docs/spec/20-types.md section 12): the value at its base type, and a
// trap obligation that the predicate — a Bool over `value` — holds.
type Guard struct {
	Base      ast.Expression
	Predicate ast.Expression
}

// Declarations are the program's record and sum-type declarations, so a
// theorem may take and pass record and sum-type values: a parameter of
// such a type is bound as an aggregate of scalar leaves — one symbolic
// parameter per field, a tag per union — under the hypothesis that every
// tag names a variant.
type Declarations struct {
	// LegacySignedDivision reproduces the opaque signed quotient used by
	// protocol and scalar evidence through version 8.
	LegacySignedDivision bool
	// EvidenceVersion selects historical theorem lowering for certificate
	// replay. The zero value uses the current rules.
	EvidenceVersion int
	// CheckedTypes supplies the result of checking each exact source expression.
	// Rewritten expressions and raw assembler fixtures may have no entry.
	CheckedTypes *typechecker.TypeEnvironment
	Records      map[string]*ast.RecordLiteral
	ADTs         map[string]*ast.ADTType
	// Constants are the program's folded scalar constants, by name. A
	// theorem that names one reads its value, as a body lowered for the
	// native backend does: without them the decider met an identifier
	// that is not a parameter and left the theorem open, so a property
	// stated over a named constant had to be restated over its literal.
	Constants map[string]Constant
	// Tables are the program's constant tables of integers, by name
	// (compiler.ProofConstantTables): a read of one, in a theorem or in a
	// callee, is the array of its element values, so a lookup into a
	// top-level table is decided rather than refused.
	Tables map[string]ConstantTable
	// LiteralConstants names the constants whose initializer is a literal
	// (an integer, a negated integer, true or false): the constants the
	// serializer written in Oak reads (prove/solver/syntax.oak
	// sr_constant), and so the only ones its Go twin, ExportSyntax, reads.
	LiteralConstants map[string]bool
}

// ConstantTable is a top-level array of fixed-width integers that no
// statement writes: its elements' width and signedness and their bit
// patterns in order.
type ConstantTable struct {
	Width  int
	Signed bool
	Values []uint64
}

// DecideTheoremWith is DecideTheorem over a program whose refinements are
// given as guards, keyed by the refinement's name — a construction in the
// body is its argument, with the predicate recorded as a trap condition
// the decider must prove impossible — and whose record and sum-type
// declarations let aggregate parameters, arguments, and results through.
func DecideTheoremWith(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]Guard, decls Declarations) Decision {
	return decideTheorem(sig, functions, guards, decls)
}

// TotalPredicate reports whether lowering a domain-membership predicate
// produced a Boolean value with no possible trap. A trap while deciding
// membership is not a counterexample to a theorem about admitted values.
func TotalPredicate(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]Guard, decls Declarations) bool {
	lowered, refusal := lowerTheorem(sig, functions, guards, decls)
	if refusal != nil {
		return false
	}
	for _, trap := range lowered.traps {
		if trap.kind != termConst || trap.value != 0 {
			return false
		}
	}
	return true
}

// CheckTheoremTotality discharges a standalone theorem's trap roots even
// when its value must be proved in another logic. The cheaper domain-
// membership gate above remains structural.
func CheckTheoremTotality(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]Guard, decls Declarations) bool {
	lowered, refusal := lowerTheorem(sig, functions, guards, decls)
	if refusal != nil {
		return false
	}
	for _, trap := range lowered.traps {
		value, known := knownBits(trap)
		if known&1 != 0 && value&1 == 0 {
			continue
		}
		// A path condition can make a trap unreachable without making
		// its term a literal. Decide just the trap roots independently
		// of the theorem's value, which Lean checks separately.
		lowered.claim = constTerm(1, 1)
		return decideLowered(lowered).Kind == DecisionProven
	}
	return true
}

// DecideTheorem decides a theorem declaration: every parameter a
// fixed-width scalar or Bool, the body in the verifier's subset (wrapping
// arithmetic, bitwise operators, comparisons, conditionals, typed locals,
// counted loops, calls to program functions in the same subset — given in
// functions — inlined; no views or data-dependent loops).
func DecideTheorem(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) Decision {
	return decideTheorem(sig, functions, nil, Declarations{})
}

func decideTheorem(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]Guard, decls Declarations) Decision {
	lowered, undecided := lowerTheorem(sig, functions, guards, decls)
	if undecided != nil {
		return *undecided
	}
	return decideLowered(lowered)
}

// theoremUnwindings are the iteration counts a theorem's data-dependent
// loops are unrolled to, in turn, until the decider proves that every loop
// has exited by then (unwindLoop): a few iterations decide a search over a
// short array cheaply, and the last bounds the unrolling's terms.
var theoremUnwindings = []int{4, 16, 64}

func evidenceAtLeast(version, first int) bool { return version == 0 || version >= first }

// Bring down one dividend bit at a time. Before each subtraction, the
// partial remainder is bounded by the dividend prefix read so far.
func unsignedByteDivision(x, d *term, remainder bool) *term {
	zero, one := constTerm(0, 8), constTerm(1, 8)
	r, q := zero, zero
	for k := 7; k >= 0; k-- {
		bit := binaryTerm("and", binaryTerm("shr", x, constTerm(uint64(k), 8)), one)
		next := binaryTerm("or", binaryTerm("shl", r, one), bit)
		take := cmpTerm("hs", next, d)
		r = iteTerm(take, binaryTerm("sub", next, d), next)
		if !remainder {
			q = binaryTerm("or", q, iteTerm(take, constTerm(1<<k, 8), zero))
		}
	}
	if remainder {
		return r
	}
	return q
}

// For x < 0, adding |d|-1 before the arithmetic shift rounds toward zero.
// The remainder uses the quotient for positive |d|, regardless of d's sign.
func signedPowerOfTwoDivision(x *term, divisor uint64, remainder bool) *term {
	w := x.width
	negative := divisor>>(w-1) != 0
	magnitude := divisor
	if negative {
		magnitude = -divisor & mask(w)
	}
	if magnitude == 0 || magnitude&(magnitude-1) != 0 {
		return nil
	}
	count := constTerm(uint64(bits.TrailingZeros64(magnitude)), w)
	sign := binaryTerm("sar", x, constTerm(uint64(w-1), w))
	bias := binaryTerm("and", sign, constTerm(magnitude-1, w))
	q := binaryTerm("sar", binaryTerm("add", x, bias), count)
	if remainder {
		return binaryTerm("sub", x, binaryTerm("shl", q, count))
	}
	if negative {
		return binaryTerm("sub", constTerm(0, w), q)
	}
	return q
}

// lowerTheorem lowers a theorem to the decider's terms, or says why it
// cannot be decided at the bit level.
func lowerTheorem(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]Guard, decls Declarations) (*loweredTheorem, *Decision) {
	var refusal *Decision
	for _, unwinding := range theoremUnwindings {
		lowered, refused, deeper := lowerTheoremUnwound(sig, functions, guards, decls, unwinding)
		if !deeper {
			return lowered, refused
		}
		refusal = refused
	}
	return nil, refusal
}

// lowerTheoremUnwound is lowerTheorem with the data-dependent loops
// unrolled to the given iterations; deeper reports a refusal that more
// iterations may lift (a loop not proved to have exited).
func lowerTheoremUnwound(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]Guard, decls Declarations, unwinding int) (_ *loweredTheorem, _ *Decision, deeper bool) {
	undecided := func(message string) (*loweredTheorem, *Decision, bool) {
		return nil, &Decision{Kind: DecisionUndecided, Message: message}, false
	}
	if sig == nil || sig.Name == nil || sig.Body == nil {
		return undecided("no body")
	}
	lowering := newLowering(sig)
	lowering.unwinding = unwinding
	// Standalone theorems need the callee's body, not merely congruence
	// between opaque applications. Native comparison may summarize the same
	// call on both sides; a law about its result must expand the definition.
	// Existing lowering/loop budgets still fail closed.
	lowering.expandCallApplications = true
	lowering.functions = functions
	lowering.guards = guards
	lowering.records, lowering.adts = decls.Records, decls.ADTs
	lowering.constants = decls.Constants
	lowering.constantTables = decls.Tables
	lowering.checkedTypes = decls.CheckedTypes
	lowering.trapsTracked = true
	lowering.exactSignedPowerOfTwo = !decls.LegacySignedDivision && evidenceAtLeast(decls.EvidenceVersion, 9)
	lowering.exactUnsignedByteDivision = !decls.LegacySignedDivision && evidenceAtLeast(decls.EvidenceVersion, 10)
	lowering.nans = &someNaNs{sig: map[*term]*term{}}
	for _, param := range sig.Parameters {
		if _, _, ok := contractBits(param.Type); ok {
			continue
		}
		if typ, ok := lowering.oakTypeOf(param.Type); ok && typ.kind != oakScalar {
			// Bound below as an aggregate of leaves, within the bound a
			// value is built to (docs/spec/125-verification.md section 4.3).
			if zeroLeaves(typ) > zeroValueLeaves {
				return undecided(fmt.Sprintf("parameter %s: %s", param.Name.Value, zeroValueTooLarge(typ)))
			}
			continue
		}
		return undecided(fmt.Sprintf("parameter %s: %s is not a fixed-width scalar, record, or sum type", param.Name.Value, typeText(param.Type)))
	}
	lowering.bindAggregateParams(sig)
	// Every union tag among the parameters names a variant: the hypothesis
	// under which the body is decided (a tag outside the declaration is
	// not a value of the type).
	assume := constTerm(1, 1)
	for _, param := range sig.Parameters {
		if local, isLocal := lowering.locals[param.Name.Value]; isLocal && local.agg != nil {
			assume = binaryTerm("and", assume, tagsNameVariants(local.agg))
			// And every refined leaf holds its predicate: the claim is about
			// the values the parameter's type admits.
			refined, reason, ok := lowering.refinementHypothesis(local.agg)
			if !ok {
				return undecided(fmt.Sprintf("parameter %s: %s", param.Name.Value, reason))
			}
			assume = binaryTerm("and", assume, refined)
		}
	}
	body := sig.Body
	if loop, isTail := tailRecursionAsLoop(sig, body); isTail {
		body = loop
	}
	t, reason, ok := lowering.lower(body, 1)
	if !ok {
		return undecided(fmt.Sprintf("the body contains %s", reason))
	}
	if len(lowering.loops) > 0 {
		return undecided("the body has a data-dependent loop")
	}
	if len(lowering.reach) > 0 || len(lowering.unwound) > 0 {
		if refusal, refuted := lowering.dischargeObligations(assume); refusal != nil {
			return nil, refusal, refuted && len(lowering.unwound) > 0
		}
	}
	// Where unsigned division uses an opaque quotient, these bounds hold
	// for every nonzero divisor: the remainder is below the divisor and
	// the quotient is at most the dividend. Exact byte circuits and
	// power-of-two shifts and masks contain no opaque quotient.
	assume = binaryTerm("and", assume, unsignedDivisionFacts(append([]*term{t}, lowering.traps...)))
	// Under the tag hypothesis: the claim holds, and no trap fires.
	t, traps := assembleTheoremRoots(assume, t, lowering.traps)
	return lowering.theoremOver(t, traps), nil, false
}

// theoremOver is the lowered theorem of the roots: the parameters they
// mention, with their widths and spellings, and the lowering's NaNs.
func (lo *oakLowering) theoremOver(claim *term, traps []*term) *loweredTheorem {
	mentioned := map[string]bool{}
	collectParams(claim, mentioned)
	for _, trap := range traps {
		collectParams(trap, mentioned)
	}
	names := make([]string, 0, len(mentioned))
	widths := map[string]int{}
	formats := map[string]LeafFormat{}
	for name := range mentioned {
		names = append(names, name)
		widths[name] = lo.declaredWidth(name)
		_, float := lo.floats[name]
		formats[name] = LeafFormat{Width: widths[name], Signed: lo.signed[name], Float: float}
	}
	sort.Strings(names)
	lowered := &loweredTheorem{claim: claim, traps: traps, names: names, widths: widths, formats: formats, nans: lo.nans}
	if lo.nans.count > 0 {
		lowered.dependent = nanDependence(append([]*term{claim}, traps...))
	}
	return lowered
}

// dischargeObligations proves, under the hypotheses on the parameters,
// what the lowering left for the decider to settle before its terms are
// the theorem's meaning (docs/spec/125-verification.md section 2):
//
//   - No quantifier body traps at any assignment of its binders (lo.reach,
//     lowerQuantifier). The decider summarizes a quantifier by its term —
//     the body over every assignment — only where it establishes that the
//     body evaluates without trapping (docs/spec/10-syntax.md section 3e).
//     A trap at an assignment the enumeration reaches would refute the
//     theorem, one past the deciding assignment never runs, and which of
//     the two happens is the ordered enumeration's to say (the exhaustive
//     rung, where the domain is small enough).
//   - Every data-dependent loop has exited by the iterations it was
//     unrolled to (lo.unwound, unwindLoop), so the unrolled loop is the
//     loop.
//
// nil means both hold; otherwise the theorem is open at the bit level.
// refuted reports an input at which an obligation holds, a loop still
// running among them: lowerTheorem then unrolls the loops further while it
// can. A check that exceeded the node budget is not unrolled further, since
// more iterations only make it larger.
func (lo *oakLowering) dischargeObligations(assume *term) (refusal *Decision, refuted bool) {
	obligations := disjoinTraps(append(append([]*term{}, lo.reach...), lo.unwound...))
	assume = binaryTerm("and", assume, unsignedDivisionFacts([]*term{obligations}))
	claim, _ := assembleTheoremRoots(assume, notTerm(obligations), nil)
	decision := decideLowered(lo.theoremOver(claim, nil))
	if decision.Kind == DecisionProven {
		return nil, false
	}
	refuted = decision.Kind == DecisionRefuted
	var kinds []string
	switch {
	case len(lo.unwound) > 0 && refuted:
		kinds = append(kinds, fmt.Sprintf("a loop may run more than %d iterations", lo.unwinding))
	case len(lo.unwound) > 0:
		kinds = append(kinds, fmt.Sprintf("the decider could not show that every loop exits within %d iterations", lo.unwinding))
	}
	if len(lo.reach) > 0 {
		kinds = append(kinds, "a quantifier body may trap before or after its deciding assignment")
	}
	message := strings.Join(kinds, ", or ")
	switch {
	case decision.Kind == DecisionRefuted && strings.HasPrefix(decision.Message, "counterexample ") && decision.Message != "counterexample ":
		message += " (at " + strings.TrimPrefix(decision.Message, "counterexample ") + ")"
	case decision.Kind == DecisionRefuted:
	default:
		message += " (" + decision.Message + ")"
	}
	return &Decision{Kind: DecisionUndecided, Message: message}, refuted
}

// unsignedDivisionFacts conjoins, for every unsigned division in the
// terms, what its operands make true of its value: with a non-zero
// divisor b and dividend a, the remainder `a - q·b` is below b and the
// quotient q is at most a. Both hold of real division, so assuming them
// cannot make a false claim decide; they are what a range claim over `%`
// needs. Signed division is left alone: its rounding toward zero makes
// the corresponding facts depend on the operands' signs.
func unsignedDivisionFacts(roots []*term) *term {
	facts := constTerm(1, 1)
	seen := map[*term]bool{}
	var walk func(*term, map[string]bool)
	walk = func(t *term, bound map[string]bool) {
		if t == nil {
			return
		}
		if len(bound) == 0 {
			if seen[t] {
				return
			}
			seen[t] = true
		}
		if t.kind == termQuant {
			nextBound := make(map[string]bool, len(bound)+1)
			for name := range bound {
				nextBound[name] = true
			}
			nextBound[t.name] = true
			walk(t.left, nextBound)
			return
		}
		if t.kind == termFloat && (t.op == "udiv" || t.op == "rv.udiv") && t.left != nil && t.right != nil && t.cond == nil && !termMentionsAny(t, bound) {
			a, b, w := t.left, t.right, t.width
			zero := constTerm(0, w)
			remainder := binaryTerm("sub", a, binaryTerm("mul", t, b))
			divides := binaryTerm("or", cmpTerm("eq", b, zero), cmpTerm("lo", remainder, b))
			bounded := binaryTerm("or", cmpTerm("eq", b, zero), cmpTerm("ls", t, a))
			facts = binaryTerm("and", facts, binaryTerm("and", truncate(divides, 1), truncate(bounded, 1)))
		}
		walk(t.left, bound)
		walk(t.right, bound)
		walk(t.cond, bound)
		for _, arg := range t.args {
			walk(arg, bound)
		}
	}
	for _, root := range roots {
		walk(root, nil)
	}
	return truncate(facts, 1)
}

// decideLowered settles the lowered theorem: the witness inputs first,
// equality-hypothesis propagation and word-level normalization next, then
// the diagrams under every variable order at once.
func decideLowered(lowered *loweredTheorem) Decision {
	if refuted, isRefuted := lowered.witnessRefutation(); isRefuted {
		return refuted
	}
	simplified := simplifyLowered(lowered)
	t, traps := simplified.claim, simplified.traps
	if holdsWordLevel(t) {
		// The claim's sides reduce to one normal form (asm/wordlevel.go):
		// it holds for every input, and the diagrams are left only the
		// trap obligations, if any.
		if len(traps) == 0 {
			return Decision{Kind: DecisionProven, Message: "by word-level normalization (both sides reduce to one polynomial modulo 2^w)"}
		}
		t = constTerm(1, 1)
		simplified = simplified.withRoots(t, traps)
	}
	if decision, decided := raceOrders(simplified); decided {
		return decision
	}
	// Simplification rebuilds the claim and its traps, and a rebuilt form
	// can pass the node budget where the lowered one fits: lattice.oak's
	// is_subtype_complete took 1097495 nodes lowered and exceeded the
	// budget simplified. The lowered theorem is the theorem itself, so a
	// decision of it is as sound; its orders run when the simplified ones
	// did not decide.
	if rebuilt(simplified, lowered) {
		if decision, decided := raceOrders(lowered); decided {
			return decision
		}
	}
	// Past the budget, the claim over its control (controlSkeleton): a
	// proof there is a proof of the theorem; a refutation or the budget
	// again is no verdict.
	if skeleton := controlSkeleton(simplified); skeleton != nil {
		if decision, decided := raceOrders(skeleton); decided && decision.Kind == DecisionProven {
			decision.Message = strings.Replace(decision.Message, "at the bit level", "at the bit level over the control skeleton", 1)
			return decision
		}
	}
	return Decision{Kind: DecisionUndecided, Message: "the bit-level decision exceeded its node budget"}
}

// raceOrders decides lt under every variable order at once, over the same
// terms: the first order to decide within the node budget stops the
// others. A proof does not depend on the order, and a theorem that is small
// under some order is decided in that order's time rather than after the
// others' failures. It reports false when every order exceeded the budget.
func raceOrders(lt *loweredTheorem) (Decision, bool) {
	blasters := lt.blasters()
	var stop atomic.Bool
	type attempt struct {
		decision Decision
		exceeded bool
	}
	results := make(chan attempt, len(blasters))
	// A racer that panics answers as an order that did not decide, and its
	// panic continues on this goroutine when the function returns, where a
	// command reports it (internal/ice).
	var crash ice.Relay
	defer crash.Rethrow()
	// Number the shared term DAG once before the variable-order attempts run.
	// Each attempt gets private value/stamp storage without writing term ids.
	evaluator := newTermEvaluator(append([]*term{lt.claim}, lt.traps...)...)
	for _, bl := range blasters {
		bl.bdd.stop = &stop
		go func(bl *blaster, evaluator *termEvaluator) {
			defer crash.Catch(func() { results <- attempt{exceeded: true} })
			if stop.Load() {
				results <- attempt{exceeded: true}
				return
			}
			bddRacerSem <- struct{}{}
			defer func() { <-bddRacerSem }()
			if stop.Load() {
				results <- attempt{exceeded: true}
				return
			}
			decision, exceeded := decideBlasted(bl, lt, lt.traps, lt.claim, lt.names, evaluator)
			results <- attempt{decision, exceeded}
		}(bl, evaluator.fork())
	}
	for range blasters {
		if a := <-results; !a.exceeded {
			stop.Store(true)
			return a.decision, true
		}
	}
	return Decision{}, false
}

// rebuilt reports whether simplification changed the theorem: its claim,
// or any trap obligation.
func rebuilt(simplified, lowered *loweredTheorem) bool {
	if simplified.claim != lowered.claim || len(simplified.traps) != len(lowered.traps) {
		return true
	}
	for i, trap := range simplified.traps {
		if trap != lowered.traps[i] {
			return true
		}
	}
	return false
}

// witnessEvaluationBudget bounds the static quantifier-cost estimate used to
// size witness inputs; witnessQuantifierStepBudget enforces a hard deterministic
// runtime cap on total quantifier body iterations across a witness pass.
const (
	witnessEvaluationBudget     = uint64(1) << 20
	witnessQuantifierStepBudget = int64(8192)
)

// quantifierEvaluations estimates the quantifier body evaluations one
// evaluation of the terms costs: a quantifier is its binder's domain times
// its body's cost, anything else the sum of its operands', at least one,
// saturating far below overflow. Shared subterms are counted once.
func quantifierEvaluations(terms []*term, memo map[*term]uint64) uint64 {
	const ceiling = uint64(1) << 40
	var cost func(t *term) uint64
	cost = func(t *term) uint64 {
		if t == nil {
			return 0
		}
		if c, seen := memo[t]; seen {
			return 0 * c // counted where first met
		}
		memo[t] = 0
		var c uint64
		if t.kind == termQuant {
			body := max(cost(t.left), 1)
			domain := uint64(1) << min(t.value, 40)
			if body > ceiling/domain {
				c = ceiling
			} else {
				c = domain * body
			}
		} else {
			for _, operand := range append([]*term{t.left, t.right, t.cond}, t.args...) {
				c += cost(operand)
				if c > ceiling {
					c = ceiling
				}
			}
		}
		memo[t] = c
		return c
	}
	total := uint64(0)
	for _, t := range terms {
		total += cost(t)
		if total > ceiling {
			total = ceiling
		}
	}
	return max(total, 1)
}

// witnessRefutation evaluates the lowered theorem on the fixed witness
// inputs first: a trapping or false case is a counterexample regardless
// of what the canonical form would say.
func (lowered *loweredTheorem) witnessRefutation() (Decision, bool) {
	t, traps, names, widths := lowered.claim, lowered.traps, lowered.names, lowered.widths
	inputs := witnessInputs(lowered.programNames(), widths)
	// A bounded quantifier is enumerated on every input: two nested u8
	// binders are 65,536 body evaluations per input and 18 million over the
	// fixed inputs, and three u8 or two u16 binders hang before the first
	// diagram (review: prover-performance finding 3). Enforce a deterministic
	// runtime step budget across the witness pass: when exhausted, evaluation
	// aborts inconclusively (never treated as refuted, proved, or trapped) and
	// falls straight through to the sound word-level and BDD deciders.
	evaluator := newTermEvaluator(append([]*term{t}, traps...)...)
	evaluator.quantBudget = witnessQuantifierStepBudget
	claimHasApplication := theoremHasGeneralApplication(t, nil)
	trapHasApplication := make([]bool, len(traps))
	for i, trap := range traps {
		trapHasApplication[i] = theoremHasGeneralApplication(trap, nil)
	}
	for _, env := range inputs {
		for i, trap := range traps {
			// A finite-call application has no executable interpretation in
			// the theorem term: applicationValue is evidence-only, while the
			// proof authority is Ackermann congruence. Its arbitrary value
			// therefore cannot turn a witness into a source-level trap.
			if trapHasApplication[i] {
				continue
			}
			val, completed := evaluator.evaluateBounded(trap, env)
			if !completed {
				return Decision{}, false
			}
			if fires, known := lowered.settled(trap, env, val); known && fires != 0 {
				return Decision{Kind: DecisionRefuted, Message: TrapRefutation(describeTyped(names, env, lowered.leafFormats())), Witness: maps.Clone(env)}, true
			}
		}
		if claimHasApplication {
			continue
		}
		// An input refutes when the claim is false there whichever NaN
		// an operation yields; one that depends on the NaN is passed over.
		val, completed := evaluator.evaluateBounded(t, env)
		if !completed {
			return Decision{}, false
		}
		if holds, known := lowered.settled(t, env, val); known && holds != 1 {
			return Decision{Kind: DecisionRefuted, Message: "counterexample " + describeTyped(names, env, lowered.leafFormats()), Witness: maps.Clone(env)}, true
		}
	}
	return Decision{}, false
}

// blasters builds the variable orders that apply to the lowered theorem:
// interleaved always, per-parameter blocks when there is more than one
// root parameter, control bits first when the control set is proper.
func (lowered *loweredTheorem) blasters() []*blaster {
	t, traps, names, widths := lowered.claim, lowered.traps, lowered.names, lowered.widths
	control := controlParams(append([]*term{t}, traps...))
	blasters := []*blaster{newBlaster(names, widths)}
	if paramGroups(names) > 1 {
		blasters = append(blasters, newGroupedBlaster(names, widths))
	}
	if len(control) > 0 && len(control) < len(names) {
		blasters = append(blasters, newControlFirstBlaster(names, widths, control))
	}
	return blasters
}

// DecideWithOrder decides the theorem under one named variable order
// (interleaved, blocks, control), with no witness pass: the Go decider as
// the cross-check of the Oak solver, whose node count it must match.
func DecideWithOrder(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]Guard, decls Declarations, order string) Decision {
	lowered, undecided := lowerTheorem(sig, functions, guards, decls)
	if undecided != nil {
		return *undecided
	}
	simplified := simplifyLowered(lowered)
	forms := []*loweredTheorem{simplified}
	if rebuilt(simplified, lowered) {
		forms = append(forms, lowered) // as decideLowered falls back
	}
	applies := false
	for _, form := range forms {
		for _, bl := range form.blasters() {
			if orderNames[bl.label] != order {
				continue
			}
			applies = true
			evaluator := newTermEvaluator(append([]*term{form.claim}, form.traps...)...)
			if decision, exceeded := decideBlasted(bl, form, form.traps, form.claim, form.names, evaluator); !exceeded {
				return decision
			}
		}
	}
	if !applies {
		return Decision{Kind: DecisionUndecided, Message: "no " + order + " order applies to the theorem"}
	}
	return Decision{Kind: DecisionUndecided, Message: "the bit-level decision exceeded its node budget under the " + order + " order"}
}

// WitnessRefutation runs only the witness pass of the decider: a
// counterexample among the fixed inputs, or nothing (the theorem may still
// be false), with the reason when the theorem cannot be lowered.
func WitnessRefutation(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]Guard, decls Declarations) (Decision, bool) {
	lowered, undecided := lowerTheorem(sig, functions, guards, decls)
	if undecided != nil {
		return *undecided, true
	}
	return lowered.witnessRefutation()
}

// controlParams names the parameters the terms read as control: those
// under the condition of a conditional (a selector compared to a constant,
// a guard) or the count of a shift. The rest are data, which flow into
// results and comparisons of results without choosing a branch.
func controlParams(terms []*term) map[string]bool {
	control := map[string]bool{}
	visited := map[*term]bool{}
	// One visited set for every collection: the parameters of a subterm
	// already collected are in control, so a second walk of it adds nothing.
	collected := map[*term]bool{}
	var walk func(t *term)
	walk = func(t *term) {
		if t == nil || visited[t] {
			return
		}
		visited[t] = true
		switch t.kind {
		case termIte:
			collectParamsVisited(t.cond, control, collected)
			walk(t.left)
			walk(t.right)
			return
		case termBinary:
			switch t.op {
			case "shl", "shr", "lsr", "asr", "sar", "ror":
				collectParamsVisited(t.right, control, collected)
			}
		}
		walk(t.cond)
		walk(t.left)
		walk(t.right)
		for _, arg := range t.args {
			walk(arg)
		}
	}
	for _, t := range terms {
		walk(t)
	}
	return control
}

// selectorParams names the parameters a conditional's condition reads
// directly: through the conditions of conditionals nested in it, never
// through their arms. In `l == 0 ? cand[0] : l == 1 ? cand[1] : ... != 0`
// the index l is the selector and the elements are the data the
// condition tests; controlParams counts both as control.
func selectorParams(terms []*term) map[string]bool {
	selectors := map[string]bool{}
	visited := map[*term]bool{}
	inCondition := map[*term]bool{}
	var condition func(t *term)
	condition = func(t *term) {
		if t == nil || inCondition[t] {
			return
		}
		inCondition[t] = true
		switch t.kind {
		case termParam:
			selectors[t.name] = true
		case termIte:
			condition(t.cond) // the arms are the data selected
		default:
			condition(t.cond)
			condition(t.left)
			condition(t.right)
			for _, arg := range t.args {
				condition(arg)
			}
		}
	}
	var walk func(t *term)
	walk = func(t *term) {
		if t == nil || visited[t] {
			return
		}
		visited[t] = true
		if t.kind == termIte {
			condition(t.cond)
		}
		walk(t.cond)
		walk(t.left)
		walk(t.right)
		for _, arg := range t.args {
			walk(arg)
		}
	}
	for _, t := range terms {
		walk(t)
	}
	return selectors
}

// decideBlasted settles the theorem with one blaster: every recorded trap
// condition must be impossible and the claim must be the true node. The
// second result reports a blown node budget, which the caller may answer
// with another variable order.
func decideBlasted(bl *blaster, lowered *loweredTheorem, traps []*term, t *term, names []string, evaluator *termEvaluator) (Decision, bool) {
	// A refutation is the assignment the diagrams found, evaluated on the
	// terms themselves: the diagrams abstract an uninterpreted operation
	// (wider integer division by a constant that is not a power of two, a
	// floating-point operation) as a fresh block, so an assignment that
	// falsifies the abstraction may satisfy the claim — division by three
	// is not any function of its operands. Only an assignment the
	// evaluation confirms is a counterexample; otherwise the claim stays
	// undecided at the bit level (open for Lean, as before).
	for _, trap := range traps {
		bits := bl.blast(trap)
		if bits == nil || bl.exceeded() {
			return Decision{}, true
		}
		if bits[0] != bddFalse {
			if theoremHasGeneralApplication(trap, nil) {
				return Decision{Kind: DecisionUndecided, Message: "the diagrams fire a trap only under an uninterpreted application; its evidence interpretation cannot establish a source-level trap"}, false
			}
			env := bl.counterexample(bits[0], bddFalse)
			evaluator.quantBudget = witnessQuantifierStepBudget
			evaluator.quantSteps, evaluator.quantAborted = 0, false
			val, completed := evaluator.evaluateBounded(trap, env)
			if !completed {
				if hasUninterpreted(trap) || lowered.dependent[trap] || termContainsSelect(trap) {
					return Decision{Kind: DecisionUndecided, Message: "counterexample confirmation exceeded its quantifier step budget"}, false
				}
				return Decision{Kind: DecisionRefuted, Message: TrapRefutation(describeTyped(names, env, lowered.leafFormats()))}, false
			}
			fires, known := lowered.settled(trap, env, val)
			if !known {
				return Decision{Kind: DecisionUndecided, Message: "the body traps at the assignment the diagrams chose only for some of the NaNs an operation may yield there (docs/spec/20-types.md section 11.3.3)"}, false
			}
			if fires == 0 {
				return Decision{Kind: DecisionUndecided, Message: "the diagrams fire a trap only under the abstraction of an uninterpreted operation; the body does not trap at the assignment they chose"}, false
			}
			return Decision{Kind: DecisionRefuted, Message: TrapRefutation(describeTyped(names, env, lowered.leafFormats()))}, false
		}
	}
	bits := bl.blast(t)
	if bits == nil || bl.exceeded() {
		return Decision{}, true
	}
	if bits[0] == bddTrue {
		order := ""
		if bl.grouped {
			order = ", " + bl.label
		}
		return Decision{Kind: DecisionProven, Message: fmt.Sprintf("at the bit level (%d BDD nodes%s)", len(bl.bdd.nodes), order), Order: orderNames[bl.label], Nodes: len(bl.bdd.nodes)}, false
	}
	if theoremHasGeneralApplication(t, nil) {
		return Decision{Kind: DecisionUndecided, Message: "the diagrams differ under an uninterpreted application; its evidence interpretation cannot establish a source-level counterexample"}, false
	}
	env := bl.counterexample(bits[0], bddTrue)
	evaluator.quantBudget = witnessQuantifierStepBudget
	evaluator.quantSteps, evaluator.quantAborted = 0, false
	val, completed := evaluator.evaluateBounded(t, env)
	if !completed {
		if hasUninterpreted(t) || lowered.dependent[t] || termContainsSelect(t) {
			return Decision{Kind: DecisionUndecided, Message: "counterexample confirmation exceeded its quantifier step budget"}, false
		}
		return Decision{Kind: DecisionRefuted, Message: "counterexample " + describeTyped(names, env, lowered.leafFormats())}, false
	}
	holds, known := lowered.settled(t, env, val)
	if !known {
		return Decision{Kind: DecisionUndecided, Message: nanDependent}, false
	}
	if holds == 1 {
		return Decision{Kind: DecisionUndecided, Message: "the diagrams differ only under the abstraction of an uninterpreted operation; the claim holds at the assignment they chose"}, false
	}
	return Decision{Kind: DecisionRefuted, Message: "counterexample " + describeTyped(names, env, lowered.leafFormats())}, false
}

// tagsNameVariants is the 1-bit term stating that every union tag inside
// an aggregate parameter is one of its declared variants' tags.
func tagsNameVariants(v *oakValue) *term {
	valid := constTerm(1, 1)
	if v == nil || v.typ == nil {
		return valid
	}
	switch v.typ.kind {
	case oakADT:
		tag := v.fields["tag"].scalar
		names := constTerm(0, 1)
		for _, variant := range v.typ.variants {
			// A variant the instance excludes names no value of it.
			if variant.excluded {
				continue
			}
			names = binaryTerm("or", names, truncate(cmpTerm("eq", tag, constTerm(uint64(variant.tag), 32)), 1))
			if variant.payload != nil {
				if payload, has := v.fields[variant.name]; has {
					valid = binaryTerm("and", valid, tagsNameVariants(payload))
				}
			}
		}
		valid = binaryTerm("and", valid, names)
	case oakRecord:
		for _, f := range v.typ.fields {
			valid = binaryTerm("and", valid, tagsNameVariants(v.fields[f.name]))
		}
	case oakArray:
		for _, element := range v.elems {
			valid = binaryTerm("and", valid, tagsNameVariants(element))
		}
	}
	return valid
}
