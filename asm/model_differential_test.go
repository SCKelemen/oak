package asm

import (
	"fmt"
	"math"
	"math/rand"
	"os"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// The verifier's Oak-side model against the interpreter, on generated
// bodies (docs/spec/94-assembler.md, "The model differential"; roadmap
// N-03). A verdict `proven` says machine code equals the model
// (oakLowering); nothing but this test says the model equals the language.
// Each generated scalar body is checked by the type checker, run by the
// interpreter on boundary and seeded random inputs, and lowered by the
// model in every way a verdict reads it; value and trap must agree.
//
// A body the model declines to lower is no disagreement (the verifier
// leaves such a body trusted): it is counted by reason.

// --- types -------------------------------------------------------------

var (
	mdUnsigned = []string{"u8", "u16", "u32", "u64"}
	mdSigned   = []string{"i8", "i16", "i32", "i64"}
	mdInts     = []string{"u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64"}
	mdFloats   = []string{"f32", "f64"}
	mdScalars  = []string{"u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f32", "f64", "Bool"}
)

func mdBits(typ string) int {
	if typ == "Bool" {
		return 1
	}
	n, _ := strconv.Atoi(typ[1:])
	return n
}

func mdIsFloat(typ string) bool  { return typ[0] == 'f' }
func mdIsSigned(typ string) bool { return typ[0] == 'i' }
func mdIsInt(typ string) bool    { return typ[0] == 'u' || typ[0] == 'i' }

// mdFamily is the integer types of typ's signedness, narrow to wide.
func mdFamily(typ string) []string {
	if mdIsSigned(typ) {
		return mdSigned
	}
	return mdUnsigned
}

func mdOtherSign(typ string) string {
	if mdIsSigned(typ) {
		return "u" + typ[1:]
	}
	return "i" + typ[1:]
}

// --- bodies ------------------------------------------------------------

// mdExpr is a generated expression: format with one %s per child. typ is
// the type the generator meant; the checker is the judge.
type mdExpr struct {
	typ    string
	label  string
	format string
	kids   []*mdExpr
}

func (e *mdExpr) String() string {
	if len(e.kids) == 0 {
		return e.format
	}
	args := make([]any, len(e.kids))
	for i, kid := range e.kids {
		args[i] = kid.String()
	}
	return fmt.Sprintf(e.format, args...)
}

// mdQ quotes an operator for a format string (the remainder's sign).
func mdQ(op string) string { return strings.ReplaceAll(op, "%", "%%") }

func mdLeaf(typ, text string) *mdExpr { return &mdExpr{typ: typ, label: "leaf", format: text} }

func mdNode(typ, label, format string, kids ...*mdExpr) *mdExpr {
	return &mdExpr{typ: typ, label: label, format: format, kids: kids}
}

type mdParam struct{ name, typ string }

// mdLocal is a local a body declares before its result: `x: T = e` with
// its type written, or `x := e` with the type the checker infers.
type mdLocal struct {
	name     string
	typ      string
	inferred bool
	expr     *mdExpr
}

type mdBody struct {
	params []mdParam
	locals []mdLocal
	result string
	expr   *mdExpr
	// family names the generator section, for the report.
	family string
	// quietOnly: the body applies min_num or max_num, whose result beside
	// a signaling NaN is unspecified (docs/spec/20-types.md section
	// 11.3.5), so its inputs hold no signaling NaN.
	quietOnly bool
	// numbers: the parameters (by index) whose inputs hold no NaN. A
	// narrower float operand of total_order, and of copysign's sign
	// operand, is widened first; the widening is an operation, which NaN
	// it yields is the implementation's (section 11.3.3), and these two
	// read that NaN's sign and payload.
	numbers map[int]bool
}

func (b *mdBody) source() string {
	parts := make([]string, len(b.params))
	for i, p := range b.params {
		parts[i] = p.name + ": " + p.typ
	}
	if len(b.locals) == 0 {
		return fmt.Sprintf("f: (%s): %s = %s\n", strings.Join(parts, ", "), b.result, b.expr.String())
	}
	var block strings.Builder
	fmt.Fprintf(&block, "f: (%s): %s {\n", strings.Join(parts, ", "), b.result)
	for _, local := range b.locals {
		if local.inferred {
			fmt.Fprintf(&block, "  %s := %s\n", local.name, local.expr.String())
		} else {
			fmt.Fprintf(&block, "  %s: %s = %s\n", local.name, local.typ, local.expr.String())
		}
	}
	fmt.Fprintf(&block, "  %s\n}\n", b.expr.String())
	return block.String()
}

func (b *mdBody) describeInput(args []uint64) string {
	parts := make([]string, len(b.params))
	for i, p := range b.params {
		parts[i] = fmt.Sprintf("%s=%s", p.name, mdDescribe(p.typ, args[i]))
	}
	return strings.Join(parts, " ")
}

func mdDescribe(typ string, bits uint64) string {
	switch {
	case typ == "Bool":
		return fmt.Sprint(bits&1 == 1)
	case typ == "f32":
		return fmt.Sprintf("%v(0x%08x)", math.Float32frombits(uint32(bits)), bits)
	case typ == "f64":
		return fmt.Sprintf("%v(0x%016x)", math.Float64frombits(bits), bits)
	case mdIsSigned(typ):
		return fmt.Sprintf("%d", int64(signExtendBits(bits, mdBits(typ))))
	}
	return fmt.Sprintf("%d", bits)
}

// mdArgument spells a value of a type as an Oak expression the interpreter
// evaluates without a checker: every pattern of every type is reachable
// through the unsigned constructor and a `bits` conversion.
func mdArgument(typ string, bits uint64) string {
	w := mdBits(typ)
	switch {
	case typ == "Bool":
		return fmt.Sprint(bits&1 == 1)
	case mdIsFloat(typ), mdIsSigned(typ):
		return fmt.Sprintf("%s_bits_u%d(u%d(%d))", typ, w, w, bits&mask(w))
	}
	return fmt.Sprintf("%s(%d)", typ, bits&mask(w))
}

// --- one body, compiled ---------------------------------------------------

type mdCompiled struct {
	body  *mdBody
	sig   *ast.FunctionStatement
	tc    *typechecker.TypeChecker
	env   *object.Environment
	width int
	float bool
}

// mdCompile parses and checks a body and loads it into an interpreter
// environment. reject is the checker's (or the parser's) first complaint.
func mdCompile(b *mdBody) (compiled *mdCompiled, reject string) {
	source := b.source()
	p := parser.New(layout.New(scanner.New(source)))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		return nil, "parse: " + errs[0]
	}
	if program == nil || len(program.Statements) != 1 {
		return nil, "parse: not one declaration"
	}
	sig, ok := program.Statements[0].(*ast.FunctionStatement)
	if !ok || sig.Body == nil {
		return nil, "parse: not a function"
	}
	tc := typechecker.New(object.NewEnvironment())
	tc.CheckProgram(program)
	if errs := tc.Errors(); len(errs) != 0 {
		return nil, errs[0]
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(tc)
	if failed, isError := evaluator.Eval(program, env).(*object.Error); isError {
		return nil, "load: " + failed.Message
	}
	return &mdCompiled{body: b, sig: sig, tc: tc, env: env, width: mdBits(b.result), float: mdIsFloat(b.result)}, ""
}

// mdResult is one side's outcome on one input.
type mdResult struct {
	declined bool   // the model does not lower this body (on this input)
	reason   string // why, or the interpreter's trap message
	trapped  bool
	value    uint64
}

func (r mdResult) describe(typ string) string {
	switch {
	case r.declined:
		return "declined (" + r.reason + ")"
	case r.trapped:
		if r.reason != "" {
			return "trap (" + r.reason + ")"
		}
		return "trap"
	}
	return mdDescribe(typ, r.value)
}

// mdTrapMessages are the interpreter errors that are the language's traps.
// Any other error is a fault of this harness or of the interpreter and
// fails the test rather than being read as a trap.
var mdTrapMessages = []string{"division by zero", "modulo by zero", "shift count out of range", "arithmetic overflow in", "(the compiled program traps)"}

// mdInterpret calls the body on the interpreter.
func (c *mdCompiled) interpret(args []uint64) (mdResult, error) {
	parts := make([]string, len(args))
	for i, p := range c.body.params {
		parts[i] = mdArgument(p.typ, args[i])
	}
	call := "f(" + strings.Join(parts, ", ") + ")"
	p := parser.New(layout.New(scanner.New(call)))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		return mdResult{}, fmt.Errorf("parsing %s: %v", call, errs)
	}
	switch v := evaluator.Eval(program, c.env).(type) {
	case *object.Integer:
		if c.float || c.body.result == "Bool" {
			return mdResult{}, fmt.Errorf("%s: an integer where %s was declared", call, c.body.result)
		}
		return mdResult{value: uint64(v.Value) & mask(c.width)}, nil
	case *object.Boolean:
		if c.body.result != "Bool" {
			return mdResult{}, fmt.Errorf("%s: a Bool where %s was declared", call, c.body.result)
		}
		if v.Value {
			return mdResult{value: 1}, nil
		}
		return mdResult{value: 0}, nil
	case *object.Float:
		if !c.float || v.Bits != c.width || v.Format != "" {
			return mdResult{}, fmt.Errorf("%s: a %d-bit float where %s was declared", call, v.Bits, c.body.result)
		}
		if c.width == 32 {
			return mdResult{value: uint64(object.Float32Bits(v.Value))}, nil
		}
		return mdResult{value: math.Float64bits(v.Value)}, nil
	case *object.Error:
		for _, trap := range mdTrapMessages {
			if strings.Contains(v.Message, trap) {
				return mdResult{trapped: true, reason: v.Message}, nil
			}
		}
		return mdResult{}, fmt.Errorf("%s: interpreter error: %s", call, v.Message)
	case nil:
		return mdResult{}, fmt.Errorf("%s: no value", call)
	default:
		return mdResult{}, fmt.Errorf("%s: unexpected %T %s", call, v, v.Inspect())
	}
}

// --- the model, each way a verdict reads it -----------------------------

// mdMode is one reading of the Oak-side model.
//
//   - witness: a concrete run (lo.concrete), what the witness search and
//     the trap witnesses evaluate (machineTrapsWhereOakYields,
//     oakTrapsWhereMachineYields).
//   - symbolic: the term asm.Verify compares the machine's term with
//     (verifyExecution: prepareLowering with no valuation), evaluated on
//     the input, and the traps of the trap-domain lowering
//     (verifyTrapDomain: trapDomainTracked), evaluated on the input.
//   - theorem: the theorem decider's lowering (lowerTheorem: trapsTracked
//     and the exact division forms), evaluated on the input.
//
// checked attaches the checker's types. The witness and symbolic modes
// attach them the way asm.Verify is handed them for a natively lowered
// body: on the function (Function.CheckedTypes), from which
// prepareLowering takes them, on both lanes. The theorem mode attaches
// them as the theorem decider is given them (prove.declarationsOf). The
// modes without them are what asm.Verify reads for a hand-written unit and
// in the asm unit tests (verifyCase): the declaration-derived fallback,
// which is where #1229's rule lived.
type mdMode struct {
	name    string
	kind    string
	checked bool
	arch    string
}

var mdModes = []mdMode{
	{name: "witness", kind: "witness"},
	{name: "witness/rv64", kind: "witness", arch: ArchRV64},
	{name: "witness/checked", kind: "witness", checked: true},
	{name: "witness/rv64/checked", kind: "witness", checked: true, arch: ArchRV64},
	{name: "symbolic", kind: "symbolic"},
	{name: "symbolic/rv64", kind: "symbolic", arch: ArchRV64},
	{name: "symbolic/checked", kind: "symbolic", checked: true},
	{name: "symbolic/rv64/checked", kind: "symbolic", checked: true, arch: ArchRV64},
	{name: "theorem", kind: "theorem"},
	{name: "theorem/checked", kind: "theorem", checked: true},
}

// mdLowered is a body lowered once, without a valuation.
type mdLowered struct {
	declined bool
	reason   string
	value    *term // the comparison's term
	tracked  *term // the trap-tracking lowering's value (the same body)
	traps    []*term
}

func (c *mdCompiled) lowering(mode mdMode, concrete map[string]uint64) (*oakLowering, *Function) {
	fn := &Function{Name: "f", Arch: mode.arch}
	if mode.checked {
		fn.CheckedTypes = c.tc.Env()
	}
	lo := prepareLowering(fn, c.sig, concrete)
	if mode.checked && lo.checkedTypes != fn.CheckedTypes {
		panic("the Oak side was prepared without the function's checked types")
	}
	return lo, fn
}

func (c *mdCompiled) lower(mode mdMode) (lowered *mdLowered) {
	defer func() {
		if r := recover(); r != nil {
			lowered = &mdLowered{declined: true, reason: fmt.Sprintf("PANIC: %v", r)}
		}
	}()
	switch mode.kind {
	case "symbolic":
		lo, fn := c.lowering(mode, nil)
		value, _, reason, ok := lo.resultTerm(fn, c.sig, c.sig.Body)
		if !ok {
			return &mdLowered{declined: true, reason: reason}
		}
		source, fn := c.lowering(mode, nil)
		source.trapDomainTracked = true
		tracked, _, reason, ok := source.resultTerm(fn, c.sig, c.sig.Body)
		if !ok {
			return &mdLowered{declined: true, reason: reason}
		}
		return &mdLowered{value: value, tracked: tracked, traps: source.traps}
	case "theorem":
		lo := newLowering(c.sig)
		lo.trapsTracked = true
		lo.exactSignedPowerOfTwo = true
		lo.exactUnsignedByteDivision = true
		if mode.checked {
			lo.checkedTypes = c.tc.Env()
		}
		value, reason, ok := lo.lower(c.sig.Body, c.width)
		if !ok {
			return &mdLowered{declined: true, reason: reason}
		}
		return &mdLowered{value: value, tracked: value, traps: lo.traps}
	}
	return nil
}

// model evaluates one mode on one input. second is the trap-tracking
// lowering's value where the mode has one of its own.
func (c *mdCompiled) model(mode mdMode, lowered *mdLowered, env map[string]uint64) (first, second mdResult) {
	defer func() {
		if r := recover(); r != nil {
			first = mdResult{declined: true, reason: fmt.Sprintf("PANIC: %v", r)}
			second = first
		}
	}()
	if mode.kind == "witness" {
		lo, fn := c.lowering(mode, env)
		value, width, reason, ok := lo.resultTerm(fn, c.sig, c.sig.Body)
		switch {
		case lo.witnessTrapped:
			first = mdResult{trapped: true}
		case !ok:
			first = mdResult{declined: true, reason: reason}
		default:
			first = mdResult{value: value.eval(env) & mask(width)}
		}
		return first, first
	}
	if lowered.declined {
		first = mdResult{declined: true, reason: lowered.reason}
		return first, first
	}
	for _, trap := range lowered.traps {
		if trap.eval(env)&1 == 1 {
			first = mdResult{trapped: true}
			return first, first
		}
	}
	first = mdResult{value: lowered.value.eval(env) & mask(c.width)}
	second = mdResult{value: lowered.tracked.eval(env) & mask(c.width)}
	return first, second
}

// mdAgree compares the interpreter's outcome with the model's: a trap on
// one side only is a disagreement; otherwise the values are bit-equal at
// the result type, a float NaN compared as a NaN (which NaN an operation
// yields is the implementation's, docs/spec/20-types.md section 11.3.3).
func (c *mdCompiled) agree(interp, model mdResult) bool {
	if interp.trapped || model.trapped {
		return interp.trapped == model.trapped
	}
	if c.float && isNaNBits(interp.value, c.width) {
		return isNaNBits(model.value, c.width)
	}
	return interp.value == model.value
}

// --- the run -----------------------------------------------------------

type mdFinding struct {
	mode   string
	source string
	input  string
	interp string
	model  string
	family string
}

type mdStats struct {
	mu           sync.Mutex
	generated    int
	rejected     map[string]int // by section
	rejectWhy    map[string]int // by normalized checker message
	bodies       map[string]int // admitted, by section
	rows         int
	interpTraps  int
	compared     map[string]int            // mode -> rows compared
	trapsAgreed  map[string]int            // mode -> rows both trapped
	declined     map[string]map[string]int // mode -> reason -> rows
	declinedAll  map[string]int            // reason -> bodies no mode lowered
	forms        map[string]int            // admitted systematic forms, by label
	faults       []string
	parseSamples []string
	// foundLines says, for each body of the found section, how each
	// reading of the model now takes it.
	foundLines []string
	findings   []mdFinding
}

func newMDStats() *mdStats {
	return &mdStats{rejected: map[string]int{}, rejectWhy: map[string]int{}, bodies: map[string]int{}, compared: map[string]int{}, trapsAgreed: map[string]int{}, declined: map[string]map[string]int{}, declinedAll: map[string]int{}, forms: map[string]int{}}
}

var (
	mdTypeNames = regexp.MustCompile(`\b([ui](8|16|32|64)|f(32|64))\b`)
	mdNumbers   = regexp.MustCompile(`-?\b[0-9][0-9a-fx.e+]*\b`)
	mdQuoted    = regexp.MustCompile(`"[^"]*"`)
)

// mdNormalize folds a message's type names and numbers so that reasons
// group.
func mdNormalize(message string) string {
	message = mdQuoted.ReplaceAllString(message, "Q")
	message = mdTypeNames.ReplaceAllString(message, "T")
	message = mdNumbers.ReplaceAllString(message, "N")
	if len(message) > 140 {
		message = message[:140]
	}
	return message
}

type mdJob struct {
	body *mdBody
	rows [][]uint64
}

// mdCheck runs one body on its rows in every mode and returns the
// disagreements. stats may be nil (the shrinker's runs).
func mdCheck(job mdJob, stats *mdStats, modes []mdMode) []mdFinding {
	compiled, reject := mdCompile(job.body)
	if stats != nil {
		stats.mu.Lock()
		stats.generated++
		if compiled == nil {
			if job.body.family == "found" {
				stats.foundLines = append(stats.foundLines, fmt.Sprintf("%s    rejected by the checker: %s", strings.Join(strings.Fields(job.body.source()), " "), reject))
			}
			stats.rejected[job.body.family]++
			stats.rejectWhy[mdNormalize(reject)]++
			if strings.HasPrefix(reject, "parse:") && len(stats.parseSamples) < 12 {
				stats.parseSamples = append(stats.parseSamples, strings.TrimSpace(job.body.source())+"    "+reject)
			}
		} else {
			stats.bodies[job.body.family]++
			stats.forms[job.body.expr.label]++
		}
		stats.mu.Unlock()
	}
	if compiled == nil {
		return nil
	}
	lowered := make([]*mdLowered, len(modes))
	for i, mode := range modes {
		lowered[i] = compiled.lower(mode)
	}
	type tally struct {
		compared, trapsAgreed int
		declined              map[string]int
	}
	tallies := make([]tally, len(modes))
	var findings []mdFinding
	var faults []string
	interpTraps := 0
	env := map[string]uint64{}
	for _, row := range job.rows {
		interp, err := compiled.interpret(row)
		if err != nil {
			faults = append(faults, fmt.Sprintf("%s    on %s: %v", job.body.source(), job.body.describeInput(row), err))
			continue
		}
		if interp.trapped {
			interpTraps++
		}
		for i, p := range job.body.params {
			env[p.name] = row[i] & mask(mdBits(p.typ))
		}
		for i, mode := range modes {
			first, second := compiled.model(mode, lowered[i], env)
			if first.declined {
				if strings.HasPrefix(first.reason, "PANIC") {
					findings = append(findings, mdFinding{mode: mode.name, source: job.body.source(), input: job.body.describeInput(row), interp: interp.describe(job.body.result), model: first.reason, family: job.body.family})
					continue
				}
				if tallies[i].declined == nil {
					tallies[i].declined = map[string]int{}
				}
				tallies[i].declined[mdNormalize(first.reason)]++
				continue
			}
			tallies[i].compared++
			if interp.trapped && first.trapped {
				tallies[i].trapsAgreed++
			}
			for _, model := range []mdResult{first, second} {
				if !compiled.agree(interp, model) {
					findings = append(findings, mdFinding{mode: mode.name, source: job.body.source(), input: job.body.describeInput(row), interp: interp.describe(job.body.result), model: model.describe(job.body.result), family: job.body.family})
					break
				}
			}
		}
	}
	if stats != nil {
		stats.mu.Lock()
		stats.rows += len(job.rows)
		stats.interpTraps += interpTraps
		everyDeclined, reason := true, ""
		for i, mode := range modes {
			stats.compared[mode.name] += tallies[i].compared
			stats.trapsAgreed[mode.name] += tallies[i].trapsAgreed
			if tallies[i].compared != 0 {
				everyDeclined = false
			}
			for why, n := range tallies[i].declined {
				if stats.declined[mode.name] == nil {
					stats.declined[mode.name] = map[string]int{}
				}
				stats.declined[mode.name][why] += n
				reason = why
			}
		}
		if everyDeclined && reason != "" {
			stats.declinedAll[reason]++
		}
		if job.body.family == "found" {
			var lowered, declined []string
			for i, mode := range modes {
				if tallies[i].compared != 0 {
					lowered = append(lowered, mode.name)
				} else {
					declined = append(declined, mode.name)
				}
			}
			line := fmt.Sprintf("%s    agrees on %d rows in [%s]", strings.Join(strings.Fields(job.body.source()), " "), len(job.rows), strings.Join(lowered, ", "))
			if len(declined) != 0 {
				line += fmt.Sprintf("; declined in [%s] (%s)", strings.Join(declined, ", "), reason)
			}
			stats.foundLines = append(stats.foundLines, line)
		}
		stats.faults = append(stats.faults, faults...)
		stats.mu.Unlock()
	}
	return findings
}

// mdShrink reduces a disagreeing body: a subexpression is replaced by one
// of its children or by a leaf while the same mode still disagrees on some
// row. The checker judges every candidate, so the result is a program.
func mdShrink(job mdJob, mode mdMode) (mdJob, mdFinding) {
	disagrees := func(candidate mdJob) (mdFinding, bool) {
		for _, f := range mdCheck(candidate, nil, []mdMode{mode}) {
			return f, true
		}
		return mdFinding{}, false
	}
	best, found := disagrees(job)
	if !found {
		return job, mdFinding{}
	}
	budget := 400
	for progress := true; progress && budget > 0; {
		progress = false
		var sites []**mdExpr
		var walk func(slot **mdExpr)
		walk = func(slot **mdExpr) {
			sites = append(sites, slot)
			for i := range (*slot).kids {
				walk(&(*slot).kids[i])
			}
		}
		walk(&job.body.expr)
		for _, site := range sites {
			original := *site
			if len(original.kids) == 0 {
				continue
			}
			candidates := append([]*mdExpr{}, original.kids...)
			for _, p := range job.body.params {
				if p.typ == original.typ {
					candidates = append(candidates, mdLeaf(p.typ, p.name))
				}
			}
			for _, candidate := range candidates {
				if budget--; budget <= 0 {
					break
				}
				*site = candidate
				if f, still := disagrees(job); still {
					best, progress = f, true
					break
				}
				*site = original
			}
			if progress {
				break
			}
		}
	}
	// One row: the first that disagrees.
	for _, row := range job.rows {
		if f, still := disagrees(mdJob{body: job.body, rows: [][]uint64{row}}); still {
			return mdJob{body: job.body, rows: [][]uint64{row}}, f
		}
	}
	return job, best
}

// --- inputs --------------------------------------------------------------

// mdCore is the small boundary set a cross product is taken over; mdEdges
// the full one rows are drawn from.
func mdCore(typ string) []uint64 {
	w := mdBits(typ)
	switch {
	case typ == "Bool":
		return []uint64{0, 1}
	case typ == "f32":
		return []uint64{0x00000000, 0x80000000, 0x3F800000, 0xC0200000, 0x7F800000, 0xFF800000, 0x7FC00000, 0x7F800001, 0x00000001, 0x7F7FFFFF, 0x4F000000, 0x3DCCCCCD}
	case typ == "f64":
		return []uint64{0x0000000000000000, 0x8000000000000000, 0x3FF0000000000000, 0xC004000000000000, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0x7FF0000000000001, 0x0000000000000001, 0x7FEFFFFFFFFFFFFF, 0x43E0000000000000, 0x3FB999999999999A}
	}
	sign := uint64(1) << uint(w-1)
	return mdDistinct([]uint64{0, 1, 2, uint64(w - 1), uint64(w), uint64(w + 1), sign - 1, sign, mask(w) - 1, mask(w)}, w)
}

func mdDistinct(values []uint64, w int) []uint64 {
	seen := map[uint64]bool{}
	var out []uint64
	for _, v := range values {
		v &= mask(w)
		if !seen[v] {
			seen[v] = true
			out = append(out, v)
		}
	}
	return out
}

func mdEdges(typ string) []uint64 {
	w := mdBits(typ)
	f32 := func(values ...float64) []uint64 {
		out := make([]uint64, len(values))
		for i, v := range values {
			out[i] = uint64(math.Float32bits(float32(v)))
		}
		return out
	}
	f64 := func(values ...float64) []uint64 {
		out := make([]uint64, len(values))
		for i, v := range values {
			out[i] = math.Float64bits(v)
		}
		return out
	}
	// The integer conversion boundaries, each side of each.
	numbers := []float64{0.5, -0.5, 0.75, 1.5, 2.5, -2.5, 3.5, 0.1, -0.1, 127, 127.5, 128, 128.5, -128, -128.5, -129, 255, 255.5, 256, 32767, 32767.5, 32768, -32768, -32768.5, -32769, 65535, 65535.5, 65536,
		2147483647, 2147483648, -2147483648, -2147483649, 4294967295, 4294967296, 16777216, 16777217, 16777218, 9007199254740992, 9007199254740993,
		9223372036854775807, -9223372036854775808, 18446744073709551615, 1e19, 1e20, -1e19, 1e30, -1e30, 1e-30, 3.4028234663852886e38, 3.4028235677973366e38, 1.401298464324817e-45, 7e-46,
		1.0000000596046448, 1.0000000596046450, 0.9999999701976776, 1e300, 1e-320, math.MaxFloat64, math.SmallestNonzeroFloat64}
	switch {
	case typ == "Bool":
		return []uint64{0, 1}
	case typ == "f32":
		return mdDistinct(append(append(mdCore(typ), 0xFFC00000, 0x7FC12345, 0xFF800001, 0x7FA00000, 0x007FFFFF, 0x00800000, 0x80000001, 0xFF7FFFFF, 0x33800000, 0x5F000000, 0xDF000000, 0xCF000000, 0x4F800000, 0x5F800000), f32(numbers...)...), 32)
	case typ == "f64":
		return mdDistinct(append(append(mdCore(typ), 0xFFF8000000000000, 0x7FF8000000012345, 0xFFF0000000000001, 0x7FF4000000000000, 0x000FFFFFFFFFFFFF, 0x0010000000000000, 0x8000000000000001, 0xFFEFFFFFFFFFFFFF, 0x3CA0000000000000, 0xC3E0000000000000, 0x41E0000000000000, 0xC1E0000000000000, 0x41F0000000000000, 0x43F0000000000000, 0x47EFFFFFE0000000, 0x47EFFFFFF0000000, 0x36A0000000000000, 0x3690000000000000), f64(numbers...)...), 64)
	}
	sign := uint64(1) << uint(w-1)
	return mdDistinct(append(mdCore(typ), 3, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 100, 127, 128, 129, 200, 255, 256, 257, 1000, 65535, 65536, sign+1, sign|1, sign>>1, mask(w)-2, mask(w)>>1, 0x5555555555555555, 0xAAAAAAAAAAAAAAAA, mask(w)-uint64(w), mask(w)-uint64(w)+1), w)
}

// mdRandomValue is a seeded value of a type: a boundary most of the time,
// else random bits of a random length (so small and large magnitudes both
// appear).
func mdRandomValue(rng *rand.Rand, typ string) uint64 {
	if edges := mdEdges(typ); rng.Intn(10) < 6 {
		return edges[rng.Intn(len(edges))]
	}
	v := rng.Uint64()
	if !mdIsFloat(typ) && typ != "Bool" {
		v >>= uint(rng.Intn(64))
		if rng.Intn(4) == 0 {
			v = -v
		}
	}
	return v & mask(mdBits(typ))
}

// admits reports whether a value is an input of the body's parameter i.
func (b *mdBody) admits(i int, v uint64) bool {
	typ := b.params[i].typ
	if !mdIsFloat(typ) {
		return true
	}
	if b.quietOnly && isSNaNBits(v, mdBits(typ)) {
		return false
	}
	return !b.numbers[i] || !isNaNBits(v, mdBits(typ))
}

// mdRows is a body's input rows: the cross product of the parameters' core
// boundary sets when it is at most cross rows, then random rows.
func mdRows(rng *rand.Rand, b *mdBody, cross, random int) [][]uint64 {
	var rows [][]uint64
	total := 1
	cores := make([][]uint64, len(b.params))
	for i, p := range b.params {
		for _, v := range mdCore(p.typ) {
			if b.admits(i, v) {
				cores[i] = append(cores[i], v)
			}
		}
		total *= len(cores[i])
		if total > cross {
			break
		}
	}
	if total <= cross {
		row := make([]uint64, len(b.params))
		var fill func(i int)
		fill = func(i int) {
			if i == len(row) {
				rows = append(rows, append([]uint64{}, row...))
				return
			}
			for _, v := range cores[i] {
				row[i] = v
				fill(i + 1)
			}
		}
		fill(0)
	}
	for range random {
		row := make([]uint64, len(b.params))
		for i, p := range b.params {
			for {
				if row[i] = mdRandomValue(rng, p.typ); b.admits(i, row[i]) {
					break
				}
			}
		}
		rows = append(rows, row)
	}
	return rows
}

// --- the systematic bodies ------------------------------------------------

// mdSystematic emits every small form over every type combination; the
// checker discards what the language does not admit.
func mdSystematic(emit func(*mdBody)) {
	a, b, c := func(t string) *mdExpr { return mdLeaf(t, "a") }, func(t string) *mdExpr { return mdLeaf(t, "b") }, func(t string) *mdExpr { return mdLeaf(t, "c") }
	var widened map[int]bool
	body := func(family, result string, expr *mdExpr, types ...string) {
		params := make([]mdParam, len(types))
		for i, t := range types {
			params[i] = mdParam{name: string(rune('a' + i)), typ: t}
		}
		quiet := strings.Contains(expr.String(), "min_num") || strings.Contains(expr.String(), "max_num")
		emit(&mdBody{params: params, result: result, expr: expr, family: family, quietOnly: quiet, numbers: widened})
	}
	results := []string{"u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f32", "f64"}
	// The minimal bodies of the disagreements this test found (2026-12-01;
	// docs/spec/94-assembler.md, "The model differential"), and their
	// neighbors: each is now lowered as the language reads it or not
	// lowered.
	for _, found := range []struct {
		result, text string
		types        []string
	}{
		// A conditional typed by its context.
		{"u16", "(-(b ? a | a))", []string{"u8", "Bool"}},
		{"u32", "(^(b ? a | 127))", []string{"u8", "Bool"}},
		{"i32", "((b ? a | c) - c)", []string{"i8", "Bool", "i8"}},
		{"u64", "((c ? b | b) + a)", []string{"u32", "u8", "Bool"}},
		{"u64", "(a + (c ? b | b))", []string{"u32", "u8", "Bool"}},
		{"u64", "((b ? a | a) << 4)", []string{"u8", "Bool"}},
		{"u32", "((b ? a | a) / c)", []string{"u8", "Bool", "u16"}},
		{"i64", "((a ? 7 | 127) - (-b))", []string{"Bool", "i8"}},
		{"u32", "((a ? 200 | 100) + b)", []string{"Bool", "u8"}},
		{"u32", "(b + (a ? 200 | 100))", []string{"Bool", "u8"}},
		{"Bool", "(((a ? 7 | 127) - b) < c)", []string{"Bool", "i8", "i8"}},
		{"Bool", "(((a ? 7 | 127) - b) < c)", []string{"Bool", "i32", "i32"}},
		{"Bool", "((-(a ? b | b)) < c)", []string{"Bool", "u8", "u32"}},
		{"Bool", "(c < (-(a ? b | b)))", []string{"Bool", "u8", "u32"}},
		{"Bool", "(((a ? b | b) + b) < c)", []string{"Bool", "u8", "u32"}},
		{"Bool", "(c < ((a ? b | b) + b))", []string{"Bool", "u8", "u32"}},
		{"u16", "u16_trunc_u32((-(a ? b | b)))", []string{"Bool", "u8"}},
		{"u32", "u32((-(a ? b | b)))", []string{"Bool", "u8"}},
		{"f32", "f32_round_i64((-(a ? b | b)))", []string{"Bool", "i8"}},
		{"i64", "i64_saturating_add((-(a ? b | b)), c)", []string{"Bool", "i8", "i64"}},
		// The arithmetic family has a type of its own.
		{"i32", "(i8_trunc_i16(a) * i16_trapping_add(a, a))", []string{"i16"}},
		{"u32", "(-u16_trapping_add(a, a))", []string{"u16"}},
		{"u32", "(-u16_saturating_add(a, a))", []string{"u16"}},
		{"u32", "(^u8_trapping_sub(8, a))", []string{"u8"}},
		{"i64", "(7 * i8_saturating_sub(a, 7))", []string{"i8"}},
		{"u16", "(a % u16_saturating_add(b, b))", []string{"u8", "u16"}},
		{"u16", "(a * u16_saturating_sub(b, u16(a)))", []string{"u8", "u16"}},
		{"i64", "(i16_trunc_i64(a) / i64_saturating_sub(i64(b), a))", []string{"i64", "i32"}},
		{"Bool", "((u32_saturating_mul(b, b) - u8_trunc_u32(b)) >= b)", []string{"u16", "u32"}},
		// Float literals: an intrinsic over literals alone is f64, a
		// conditional of literals is typed by its context, and a named
		// conversion's operand has the named type.
		{"Bool", "is_normal(1.0e-40)", []string{"f64"}},
		{"f64", "(copysign(100.0, 0.0) / a)", []string{"f32"}},
		{"f64", "min(a, abs(16777217.0))", []string{"f32"}},
		{"f64", "(abs(4294967296.0) * a)", []string{"f32"}},
		{"f64", "f64((a / abs(0.1)))", []string{"f32"}},
		{"i64", "i64_saturating_f64((min((-2.5), 0.0) / a))", []string{"f32"}},
		{"f64", "((a ? 0.1 | 2.5) - b)", []string{"Bool", "f32"}},
		{"f32", "((a ? 0.1 | 2.5) - b)", []string{"Bool", "f32"}},
		{"f64", "min(b, (a ? 0.1 | 2.5))", []string{"Bool", "f32"}},
		{"f32", "f32_round_f64((1.0e30 - (-0.0)))", []string{"f64"}},
		{"f32", "f32_round_f64(0.1)", []string{"f64"}},
		{"f32", "f32_round_f64((0.1 + 0.2))", []string{"f64"}},
		{"f32", "f32_round_f64(1.0000000596046448)", []string{"f64"}},
		{"f32", "((0.1 + 0.2) * a)", []string{"f32"}},
		{"f64", "((0.1 + 0.2) * a)", []string{"f32"}},
	} {
		body("found", found.result, mdLeaf(found.result, found.text), found.types...)
	}
	// Locals: a declared type is its initializer's context; an inferred
	// local has the initializer's own type.
	for _, found := range []struct {
		result string
		locals []mdLocal
		text   string
		types  []string
	}{
		{"u32", []mdLocal{{name: "x", typ: "u16", expr: mdLeaf("u16", "(-(b ? a | a))")}}, "x", []string{"u8", "Bool"}},
		{"u32", []mdLocal{{name: "x", inferred: true, expr: mdLeaf("u8", "(-(b ? a | a))")}}, "x", []string{"u8", "Bool"}},
		{"u32", []mdLocal{{name: "x", inferred: true, expr: mdLeaf("u8", "((b ? a | a) + a)")}}, "(x + c)", []string{"u8", "Bool", "u32"}},
		{"i32", []mdLocal{{name: "x", inferred: true, expr: mdLeaf("i8", "((b ? 7 | 127) - a)")}}, "x", []string{"i8", "Bool"}},
		{"i64", []mdLocal{{name: "x", inferred: true, expr: mdLeaf("i8", "((b ? 7 | 127) - a)")}}, "(x + c)", []string{"i8", "Bool", "i64"}},
		{"u16", []mdLocal{{name: "x", inferred: true, expr: mdLeaf("u8", "(a + a)")}}, "(x + c)", []string{"u8", "Bool", "u16"}},
		{"f64", []mdLocal{{name: "x", inferred: true, expr: mdLeaf("f64", "(b ? 0.1 | 2.5)")}}, "(x - a)", []string{"f32", "Bool"}},
		{"f64", []mdLocal{{name: "x", inferred: true, expr: mdLeaf("f64", "abs(0.1)")}}, "(x * a)", []string{"f32", "Bool"}},
	} {
		params := make([]mdParam, len(found.types))
		for i, t := range found.types {
			params[i] = mdParam{name: string(rune('a' + i)), typ: t}
		}
		emit(&mdBody{params: params, locals: found.locals, result: found.result, expr: mdLeaf(found.result, found.text), family: "found"})
	}
	// The identity, every type into every result: the harness's own check
	// and the widening at a return.
	for _, t := range mdScalars {
		for _, r := range mdScalars {
			body("identity", r, mdNode(t, "identity "+t+"->"+r, "%s", a(t)), t)
		}
	}
	// Every binary operator over every ordered pair, into every result.
	for _, op := range []string{"+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^"} {
		for _, t1 := range mdScalars {
			for _, t2 := range mdScalars {
				for _, r := range results {
					body("binary", r, mdNode(r, fmt.Sprintf("%s %s %s -> %s", t1, op, t2, r), "(%s "+mdQ(op)+" %s)", a(t1), b(t2)), t1, t2)
				}
			}
		}
	}
	for _, op := range []string{"==", "!=", "<", "<=", ">", ">=", "&&", "||"} {
		for _, t1 := range mdScalars {
			for _, t2 := range mdScalars {
				body("comparison", "Bool", mdNode("Bool", fmt.Sprintf("%s %s %s", t1, op, t2), "(%s "+mdQ(op)+" %s)", a(t1), b(t2)), t1, t2)
			}
		}
	}
	// Unary operators.
	for _, op := range []string{"-", "^", "!"} {
		for _, t := range mdScalars {
			for _, r := range mdScalars {
				body("unary", r, mdNode(r, fmt.Sprintf("%s%s -> %s", op, t, r), "("+mdQ(op)+"%s)", a(t)), t)
			}
		}
	}
	// A narrower operation inside a wider one, and inside a comparison:
	// the inner operation wraps at its own width whichever side it is on.
	for _, family := range [][]string{mdUnsigned, mdSigned, mdFloats} {
		inner := []string{"+", "-", "*"}
		outer := []string{"+", "-", "*", "/", "%", "<", "==", ">="}
		for _, t1 := range family {
			for _, t2 := range family {
				for _, t3 := range family {
					for _, in := range inner {
						for _, out := range outer {
							result := []string{"Bool"}
							if out != "<" && out != "==" && out != ">=" {
								result = family
							}
							for _, r := range result {
								label := fmt.Sprintf("(%s %s %s) %s %s -> %s", t1, in, t2, out, t3, r)
								body("nested", r, mdNode(r, label, "((%s "+in+" %s) "+mdQ(out)+" %s)", a(t1), b(t2), c(t3)), t1, t2, t3)
								body("nested", r, mdNode(r, "flipped "+label, "(%s "+mdQ(out)+" (%s "+in+" %s))", c(t3), a(t1), b(t2)), t1, t2, t3)
							}
						}
					}
				}
			}
		}
	}
	// A unary operation and a shift inside a wider context.
	for _, family := range [][]string{mdUnsigned, mdSigned} {
		for _, t1 := range family {
			for _, t2 := range family {
				for _, r := range family {
					for _, op := range []string{"+", "*", "<"} {
						result := r
						if op == "<" {
							result = "Bool"
						}
						body("nested", result, mdNode(result, fmt.Sprintf("(-%s) %s %s -> %s", t1, op, t2, result), "((-%s) "+mdQ(op)+" %s)", a(t1), b(t2)), t1, t2)
						body("nested", result, mdNode(result, fmt.Sprintf("(^%s) %s %s -> %s", t1, op, t2, result), "((^%s) "+mdQ(op)+" %s)", a(t1), b(t2)), t1, t2)
						body("nested", result, mdNode(result, fmt.Sprintf("(%s << %s) %s %s -> %s", t1, t1, op, t2, result), "((%s << %s) "+mdQ(op)+" %s)", a(t1), c(t1), b(t2)), t1, t2, t1)
						body("nested", result, mdNode(result, fmt.Sprintf("(%s >> %s) %s %s -> %s", t1, t1, op, t2, result), "((%s >> %s) "+mdQ(op)+" %s)", a(t1), c(t1), b(t2)), t1, t2, t1)
						body("nested", result, mdNode(result, fmt.Sprintf("(%s / %s) %s %s -> %s", t1, t1, op, t2, result), "((%s / %s) "+mdQ(op)+" %s)", a(t1), c(t1), b(t2)), t1, t2, t1)
					}
				}
			}
		}
	}
	// Constructors and the named conversions, every pair; and each
	// conversion's value in a wider context.
	for _, target := range mdScalars {
		for _, source := range mdScalars {
			body("conversion", target, mdNode(target, fmt.Sprintf("%s(%s)", target, source), target+"(%s)", a(source)), source)
			for _, op := range []string{"trunc", "saturating", "bits", "round"} {
				name := fmt.Sprintf("%s_%s_%s", target, op, source)
				body("conversion", target, mdNode(target, name, name+"(%s)", a(source)), source)
				if mdIsInt(target) {
					family := mdFamily(target)
					wide := family[len(family)-1]
					if wide != target {
						body("conversion", wide, mdNode(wide, name+" -> "+wide, name+"(%s)", a(source)), source)
						body("conversion", wide, mdNode(wide, name+" + "+wide, "("+name+"(%s) + %s)", a(source), b(wide)), source, wide)
						body("conversion", "Bool", mdNode("Bool", name+" < "+wide, "("+name+"(%s) < %s)", a(source), b(wide)), source, wide)
					}
				}
			}
		}
	}
	// The saturating and trapping arithmetic family.
	for _, t := range mdInts {
		for _, kind := range []string{"add", "sub", "mul"} {
			for _, op := range []string{"saturating", "trapping"} {
				name := fmt.Sprintf("%s_%s_%s", t, op, kind)
				body("arithmetic family", t, mdNode(t, name, name+"(%s, %s)", a(t), b(t)), t, t)
				family := mdFamily(t)
				if wide := family[len(family)-1]; wide != t {
					body("arithmetic family", wide, mdNode(wide, name+" -> "+wide, name+"(%s, %s)", a(t), b(t)), t, t)
				}
			}
		}
	}
	// The float intrinsics over every width combination.
	for _, name := range []string{"abs", "sqrt", "floor", "ceil", "trunc", "round", "round_even", "is_nan", "is_finite", "is_infinite", "is_normal"} {
		for _, t := range mdFloats {
			for _, r := range []string{"f32", "f64", "Bool"} {
				body("intrinsic", r, mdNode(r, fmt.Sprintf("%s(%s) -> %s", name, t, r), name+"(%s)", a(t)), t)
			}
		}
	}
	for _, name := range []string{"copysign", "min", "max", "min_num", "max_num", "total_order"} {
		for _, t1 := range mdFloats {
			for _, t2 := range mdFloats {
				for _, r := range []string{"f32", "f64", "Bool"} {
					widened = nil
					switch {
					case name == "total_order" && t1 == "f32" && t2 == "f64":
						widened = map[int]bool{0: true}
					case (name == "total_order" || name == "copysign") && t1 == "f64" && t2 == "f32":
						widened = map[int]bool{1: true}
					}
					body("intrinsic", r, mdNode(r, fmt.Sprintf("%s(%s, %s) -> %s", name, t1, t2, r), name+"(%s, %s)", a(t1), b(t2)), t1, t2)
					widened = nil
				}
			}
		}
	}
	for _, t1 := range mdFloats {
		for _, t2 := range mdFloats {
			for _, t3 := range mdFloats {
				for _, r := range mdFloats {
					body("intrinsic", r, mdNode(r, fmt.Sprintf("fma(%s, %s, %s) -> %s", t1, t2, t3, r), "fma(%s, %s, %s)", a(t1), b(t2), c(t3)), t1, t2, t3)
				}
			}
		}
	}
	// Conditionals with arms of two types, and the short-circuit operators
	// over a trapping right operand: the trap is taken only where the
	// operand is evaluated.
	for _, t1 := range mdScalars {
		for _, t2 := range mdScalars {
			for _, r := range mdScalars {
				body("conditional", r, mdNode(r, fmt.Sprintf("Bool ? %s | %s -> %s", t1, t2, r), "(%s ? %s | %s)", a("Bool"), b(t1), c(t2)), "Bool", t1, t2)
			}
		}
	}
	for _, t := range mdInts {
		zero := mdLeaf(t, "0")
		body("short circuit", "Bool", mdNode("Bool", "!= 0 && / "+t, "((%s != %s) && ((%s / %s) == %s))", a(t), zero, b(t), a(t), c(t)), t, t, t)
		body("short circuit", "Bool", mdNode("Bool", "== 0 || % "+t, "((%s == %s) || ((%s %% %s) == %s))", a(t), zero, b(t), a(t), c(t)), t, t, t)
		body("short circuit", "Bool", mdNode("Bool", "&& unguarded / "+t, "((%s != %s) && ((%s / %s) == %s))", c(t), zero, b(t), a(t), c(t)), t, t, t)
		body("short circuit", t, mdNode(t, "== 0 ? b | b / a "+t, "((%s == %s) ? %s | (%s / %s))", a(t), zero, b(t), b(t), a(t)), t, t)
		body("short circuit", t, mdNode(t, "trapping arm "+t, "(%s ? (%s / %s) | (%s %% %s))", c("Bool"), a(t), b(t), b(t), a(t)), t, t, "Bool")
		if !mdIsSigned(t) {
			body("short circuit", t, mdNode(t, "guarded shift "+t, "((%s < %s) ? (%s << %s) | (%s >> %s))", a(t), mdLeaf(t, strconv.Itoa(mdBits(t))), b(t), a(t), b(t), mdLeaf(t, "1")), t, t)
		}
	}
	// Literal operands: divisors (the power-of-two forms the model
	// rewrites), shift counts at and around the width, and negatives.
	for _, t := range mdInts {
		w := mdBits(t)
		for _, lit := range []string{"0", "1", "2", "3", "4", "7", "8", "16", "64", "127", "128", "255", "256", "(-1)", "(-2)", "(-4)", "(-128)", "(-3)"} {
			for _, op := range []string{"/", "%", "+", "-", "*", "<", "=="} {
				result := t
				if op == "<" || op == "==" {
					result = "Bool"
				}
				body("literal", result, mdNode(result, fmt.Sprintf("%s %s literal", t, op), "(%s "+mdQ(op)+" "+lit+")", a(t)), t)
				body("literal", result, mdNode(result, fmt.Sprintf("literal %s %s", op, t), "("+lit+" "+mdQ(op)+" %s)", a(t)), t)
			}
		}
		for _, count := range []int{0, 1, w - 1, w, w + 1, 2 * w} {
			for _, op := range []string{"<<", ">>"} {
				body("literal", t, mdNode(t, fmt.Sprintf("%s %s literal", t, op), fmt.Sprintf("(%%s %s %d)", op, count), a(t)), t)
				body("literal", t, mdNode(t, fmt.Sprintf("%s %s typed literal", t, op), fmt.Sprintf("(%%s %s %s(%d))", op, t, count), a(t)), t)
			}
		}
	}
	for _, t := range mdFloats {
		for _, lit := range []string{"0.0", "1.0", "0.1", "2.5", "16777217.0", "1.0e30", "1.0e-40", "(-0.0)", "(-1.5)"} {
			for _, op := range []string{"+", "-", "*", "/", "<", "==", "!="} {
				result := t
				if op == "<" || op == "==" || op == "!=" {
					result = "Bool"
				}
				body("literal", result, mdNode(result, fmt.Sprintf("%s %s literal", t, op), "(%s "+mdQ(op)+" "+lit+")", a(t)), t)
				body("literal", result, mdNode(result, fmt.Sprintf("literal %s %s", op, t), "("+lit+" "+mdQ(op)+" %s)", a(t)), t)
			}
		}
	}
}

// --- the random bodies ----------------------------------------------------

type mdGen struct {
	rng    *rand.Rand
	params []mdParam
	// noBits: inside an operand of min_num or max_num, where a signaling
	// NaN makes the result unspecified, no `bits` conversion makes one.
	noBits  int
	minNums int
}

func (g *mdGen) pick(options ...string) string { return options[g.rng.Intn(len(options))] }

func (g *mdGen) paramsOf(typ string) []string {
	var names []string
	for _, p := range g.params {
		if p.typ == typ {
			names = append(names, p.name)
		}
	}
	return names
}

// narrower is a type that widens implicitly to typ (itself included).
func (g *mdGen) operandType(typ string) string {
	if g.rng.Intn(100) < 65 {
		return typ
	}
	if mdIsFloat(typ) {
		return "f32"
	}
	family := mdFamily(typ)
	for i, t := range family {
		if t == typ {
			return family[g.rng.Intn(i+1)]
		}
	}
	return typ
}

func (g *mdGen) intLiteral(typ string) *mdExpr {
	w := mdBits(typ)
	sign := uint64(1) << uint(w-1)
	values := []uint64{0, 1, 2, 3, 4, 5, 7, 8, 16, uint64(w - 1), uint64(w), uint64(w + 1), sign - 1, sign, mask(w), mask(w) - 1, 100, 255}
	v := values[g.rng.Intn(len(values))] & mask(w)
	if mdIsSigned(typ) {
		signed := int64(signExtendBits(v, w))
		switch {
		case signed >= 0 && g.rng.Intn(2) == 0:
			return mdLeaf(typ, fmt.Sprintf("%d", signed))
		case signed < 0 && signed != int64(signExtendBits(sign, w)) && g.rng.Intn(2) == 0:
			return mdLeaf(typ, fmt.Sprintf("(-%d)", -signed))
		}
		return mdLeaf(typ, fmt.Sprintf("%s_bits_u%d(u%d(%d))", typ, w, w, v))
	}
	if v < sign && g.rng.Intn(2) == 0 {
		return mdLeaf(typ, fmt.Sprintf("%d", v))
	}
	return mdLeaf(typ, fmt.Sprintf("%s(%d)", typ, v))
}

// convertInt moves an integer expression to another integer type through
// the conversions the language has.
func (g *mdGen) convertInt(e *mdExpr, target string) *mdExpr {
	if e.typ == target {
		return e
	}
	if mdIsSigned(e.typ) != mdIsSigned(target) {
		other := mdOtherSign(e.typ)
		e = mdNode(other, "bits", fmt.Sprintf("%s_bits_%s(%%s)", other, e.typ), e)
	}
	switch {
	case mdBits(e.typ) < mdBits(target):
		return mdNode(target, "widen", target+"(%s)", e)
	case mdBits(e.typ) > mdBits(target):
		return mdNode(target, "trunc", fmt.Sprintf("%s_%s_%s(%%s)", target, g.pick("trunc", "trunc", "saturating"), e.typ), e)
	}
	return e
}

func (g *mdGen) intLeaf(typ string) *mdExpr {
	roll := g.rng.Intn(100)
	if names := g.paramsOf(typ); len(names) > 0 && roll < 65 {
		return mdLeaf(typ, names[g.rng.Intn(len(names))])
	}
	if roll < 80 {
		if narrow := g.operandType(typ); narrow != typ {
			if names := g.paramsOf(narrow); len(names) > 0 {
				return mdLeaf(narrow, names[g.rng.Intn(len(names))])
			}
		}
	}
	if roll < 90 {
		var ints []mdParam
		for _, p := range g.params {
			if mdIsInt(p.typ) {
				ints = append(ints, p)
			}
		}
		if len(ints) > 0 {
			p := ints[g.rng.Intn(len(ints))]
			return g.convertInt(mdLeaf(p.typ, p.name), typ)
		}
	}
	return g.intLiteral(typ)
}

func (g *mdGen) wider(typ string) (string, bool) {
	family := mdFamily(typ)
	for i, t := range family {
		if t == typ && i+1 < len(family) {
			return family[i+1+g.rng.Intn(len(family)-i-1)], true
		}
	}
	return "", false
}

func (g *mdGen) narrower(typ string) (string, bool) {
	family := mdFamily(typ)
	for i, t := range family {
		if t == typ && i > 0 {
			return family[g.rng.Intn(i)], true
		}
	}
	return "", false
}

func (g *mdGen) intExpr(typ string, depth int) *mdExpr {
	if depth <= 0 || g.rng.Intn(100) < 12 {
		return g.intLeaf(typ)
	}
	w := mdBits(typ)
	unsigned := !mdIsSigned(typ)
	sub := func() *mdExpr { return g.intExpr(g.operandType(typ), depth-1) }
	same := func() *mdExpr { return g.intExpr(typ, depth-1) }
	for {
		switch roll := g.rng.Intn(100); {
		case roll < 22:
			op := g.pick("+", "-", "*")
			return mdNode(typ, op, "(%s "+mdQ(op)+" %s)", sub(), sub())
		case roll < 32:
			op := g.pick("/", "%")
			if g.rng.Intn(100) < 40 {
				divisor := g.pick("1", "2", "3", "4", "8", "16", "64", "128", "(-1)", "(-2)", "(-8)", "0", "7")
				return mdNode(typ, op+" literal", "(%s "+mdQ(op)+" "+divisor+")", sub())
			}
			return mdNode(typ, op, "(%s "+mdQ(op)+" %s)", sub(), sub())
		case roll < 42:
			if !unsigned && g.rng.Intn(10) != 0 {
				continue // the checker refuses bitwise operators on signed values
			}
			op := g.pick("&", "|", "^")
			return mdNode(typ, op, "(%s "+mdQ(op)+" %s)", sub(), sub())
		case roll < 52:
			if !unsigned && g.rng.Intn(10) != 0 {
				continue
			}
			op := g.pick("<<", ">>")
			switch g.rng.Intn(3) {
			case 0:
				return mdNode(typ, op+" literal", fmt.Sprintf("(%%s %s %d)", op, g.rng.Intn(w+2)), same())
			case 1:
				// A count held below the width, mostly.
				return mdNode(typ, op+" bounded", fmt.Sprintf("(%%s %s (%%s %%%% %s(%d)))", op, typ, w+g.rng.Intn(2)), same(), same())
			}
			return mdNode(typ, op, "(%s "+mdQ(op)+" %s)", same(), same())
		case roll < 56:
			return mdNode(typ, "neg", "(-%s)", sub())
		case roll < 59:
			if !unsigned && g.rng.Intn(10) != 0 {
				continue
			}
			return mdNode(typ, "complement", "(^%s)", sub())
		case roll < 67:
			return mdNode(typ, "conditional", "(%s ? %s | %s)", g.boolExpr(depth-1), sub(), sub())
		case roll < 72:
			if narrow, ok := g.narrower(typ); ok {
				return mdNode(typ, "widen", typ+"(%s)", g.intExpr(narrow, depth-1))
			}
		case roll < 78:
			if wide, ok := g.wider(typ); ok {
				op := g.pick("trunc", "saturating")
				return mdNode(typ, op, fmt.Sprintf("%s_%s_%s(%%s)", typ, op, wide), g.intExpr(wide, depth-1))
			}
		case roll < 83:
			other := mdOtherSign(typ)
			return mdNode(typ, "bits", fmt.Sprintf("%s_bits_%s(%%s)", typ, other), g.intExpr(other, depth-1))
		case roll < 88:
			name := fmt.Sprintf("%s_%s_%s", typ, g.pick("saturating", "trapping"), g.pick("add", "sub", "mul"))
			return mdNode(typ, "arithmetic family", name+"(%s, %s)", same(), same())
		case roll < 95:
			source := g.pick("f32", "f64")
			op := g.pick("trunc", "saturating")
			return mdNode(typ, op+" float", fmt.Sprintf("%s_%s_%s(%%s)", typ, op, source), g.floatExpr(source, depth-1))
		default:
			if (typ == "u32" || typ == "u64") && g.noBits == 0 {
				// The bits of a copy only: which NaN an operation yields
				// is the implementation's.
				source := "f" + typ[1:]
				return mdNode(typ, "bits of float", fmt.Sprintf("%s_bits_%s(%%s)", typ, source), g.floatCopy(source))
			}
		}
	}
}

var mdFloatLiterals = []string{"0.0", "1.0", "2.0", "0.5", "0.1", "2.5", "3.0", "100.0", "16777217.0", "1.0e30", "1.0e-40", "4294967296.0", "(-0.0)", "(-1.0)", "(-2.5)"}

// floatCopy is a float whose bits are specified: a parameter, a literal,
// or a sign-bit operation of one (docs/spec/20-types.md section 11.3.3,
// copies keep the pattern).
func (g *mdGen) floatCopy(typ string) *mdExpr {
	names := g.paramsOf(typ)
	switch roll := g.rng.Intn(100); {
	case len(names) > 0 && roll < 60:
		return mdLeaf(typ, names[g.rng.Intn(len(names))])
	case len(names) > 0 && roll < 70:
		return mdNode(typ, "neg float", "(-%s)", mdLeaf(typ, names[g.rng.Intn(len(names))]))
	case len(names) > 0 && roll < 78:
		return mdNode(typ, "abs", "abs(%s)", mdLeaf(typ, names[g.rng.Intn(len(names))]))
	case roll < 88 && g.noBits == 0:
		source := "u" + typ[1:]
		return mdNode(typ, "float of bits", fmt.Sprintf("%s_bits_%s(%%s)", typ, source), g.intLeaf(source))
	}
	return mdLeaf(typ, g.pick(mdFloatLiterals...))
}

func (g *mdGen) floatLeaf(typ string) *mdExpr {
	roll := g.rng.Intn(100)
	if names := g.paramsOf(typ); len(names) > 0 && roll < 65 {
		return mdLeaf(typ, names[g.rng.Intn(len(names))])
	}
	if typ == "f64" && roll < 80 {
		if names := g.paramsOf("f32"); len(names) > 0 {
			return mdLeaf("f32", names[g.rng.Intn(len(names))])
		}
	}
	if roll < 88 {
		source := g.pick(mdInts...)
		return mdNode(typ, "round int", fmt.Sprintf("%s_round_%s(%%s)", typ, source), g.intLeaf(source))
	}
	return mdLeaf(typ, g.pick(mdFloatLiterals...))
}

func (g *mdGen) floatExpr(typ string, depth int) *mdExpr {
	if depth <= 0 || g.rng.Intn(100) < 12 {
		return g.floatLeaf(typ)
	}
	sub := func() *mdExpr { return g.floatExpr(g.operandType(typ), depth-1) }
	for {
		switch roll := g.rng.Intn(100); {
		case roll < 30:
			op := g.pick("+", "-", "*", "/")
			return mdNode(typ, "float "+op, "(%s "+mdQ(op)+" %s)", sub(), sub())
		case roll < 36:
			return mdNode(typ, "neg float", "(-%s)", sub())
		case roll < 41:
			return mdNode(typ, "abs", "abs(%s)", sub())
		case roll < 46:
			// The sign operand is a copy at the operation's own width:
			// a widened one's NaN sign is the implementation's.
			return mdNode(typ, "copysign", "copysign(%s, %s)", sub(), g.floatCopy(typ))
		case roll < 53:
			name := g.pick("min", "max")
			return mdNode(typ, name, name+"(%s, %s)", sub(), sub())
		case roll < 57:
			name := g.pick("min_num", "max_num")
			g.noBits++
			g.minNums++
			left, right := sub(), sub()
			g.noBits--
			return mdNode(typ, name, name+"(%s, %s)", left, right)
		case roll < 61:
			return mdNode(typ, "sqrt", "sqrt(%s)", sub())
		case roll < 65:
			return mdNode(typ, "fma", "fma(%s, %s, %s)", sub(), sub(), sub())
		case roll < 71:
			if typ == "f64" {
				return mdNode(typ, "widen float", "f64(%s)", g.floatExpr("f32", depth-1))
			}
			return mdNode(typ, "round float", "f32_round_f64(%s)", g.floatExpr("f64", depth-1))
		case roll < 78:
			source := g.pick(mdInts...)
			return mdNode(typ, "round int", fmt.Sprintf("%s_round_%s(%%s)", typ, source), g.intExpr(source, depth-1))
		case roll < 82:
			if g.noBits == 0 {
				source := "u" + typ[1:]
				return mdNode(typ, "float of bits", fmt.Sprintf("%s_bits_%s(%%s)", typ, source), g.intExpr(source, depth-1))
			}
		case roll < 92:
			return mdNode(typ, "conditional", "(%s ? %s | %s)", g.boolExpr(depth-1), sub(), sub())
		case roll < 95:
			name := g.pick("floor", "ceil", "trunc", "round", "round_even")
			return mdNode(typ, name, name+"(%s)", sub())
		default:
			return g.floatLeaf(typ)
		}
	}
}

func (g *mdGen) boolExpr(depth int) *mdExpr {
	comparison := func(d int) *mdExpr {
		op := g.pick("==", "!=", "<", "<=", ">", ">=")
		if g.rng.Intn(100) < 30 {
			t := g.pick(mdFloats...)
			return mdNode("Bool", "float "+op, "(%s "+mdQ(op)+" %s)", g.floatExpr(g.operandType(t), d), g.floatExpr(g.operandType(t), d))
		}
		t := g.pick(mdInts...)
		return mdNode("Bool", op, "(%s "+mdQ(op)+" %s)", g.intExpr(g.operandType(t), d), g.intExpr(g.operandType(t), d))
	}
	if depth <= 0 || g.rng.Intn(100) < 10 {
		roll := g.rng.Intn(100)
		if names := g.paramsOf("Bool"); len(names) > 0 && roll < 50 {
			return mdLeaf("Bool", names[g.rng.Intn(len(names))])
		}
		if roll < 60 {
			return mdLeaf("Bool", g.pick("true", "false"))
		}
		return comparison(0)
	}
	switch roll := g.rng.Intn(100); {
	case roll < 45:
		return comparison(depth - 1)
	case roll < 57:
		return mdNode("Bool", "&&", "(%s && %s)", g.boolExpr(depth-1), g.boolExpr(depth-1))
	case roll < 69:
		return mdNode("Bool", "||", "(%s || %s)", g.boolExpr(depth-1), g.boolExpr(depth-1))
	case roll < 77:
		return mdNode("Bool", "!", "(!%s)", g.boolExpr(depth-1))
	case roll < 85:
		name := g.pick("is_nan", "is_finite", "is_infinite", "is_normal")
		return mdNode("Bool", name, name+"(%s)", g.floatExpr(g.pick(mdFloats...), depth-1))
	case roll < 88:
		t := g.pick(mdFloats...)
		return mdNode("Bool", "total_order", "total_order(%s, %s)", g.floatCopy(t), g.floatCopy(t))
	case roll < 95:
		return mdNode("Bool", "conditional", "(%s ? %s | %s)", g.boolExpr(depth-1), g.boolExpr(depth-1), g.boolExpr(depth-1))
	default:
		op := g.pick("==", "!=")
		return mdNode("Bool", "Bool "+op, "(%s "+mdQ(op)+" %s)", g.boolExpr(depth-1), g.boolExpr(depth-1))
	}
}

func (g *mdGen) expr(typ string, depth int) *mdExpr {
	switch {
	case typ == "Bool":
		return g.boolExpr(depth)
	case mdIsFloat(typ):
		return g.floatExpr(typ, depth)
	}
	return g.intExpr(typ, depth)
}

// mdRandomBody is one seeded body: two to four parameters of random
// types, a result type, an expression of bounded depth.
func mdRandomBody(rng *rand.Rand, maxDepth int) *mdBody {
	g := &mdGen{rng: rng}
	// Weighted toward the integers; a body's parameters mostly share a
	// signedness so that most leaves have a parameter.
	pool := mdScalars
	switch rng.Intn(5) {
	case 0:
		pool = append(append([]string{}, mdUnsigned...), "Bool")
	case 1:
		pool = append(append([]string{}, mdSigned...), "Bool")
	case 2:
		pool = append(append([]string{}, mdFloats...), "Bool", "u32", "i64")
	}
	for i := range 2 + rng.Intn(3) {
		g.params = append(g.params, mdParam{name: string(rune('a' + i)), typ: pool[rng.Intn(len(pool))]})
	}
	params := append([]mdParam{}, g.params...)
	// One body in four declares locals first: the declared type is the
	// initializer's context, and an inferred one has none.
	var locals []mdLocal
	family := "random"
	if rng.Intn(4) == 0 {
		family = "random with locals"
		for i := range 1 + rng.Intn(2) {
			local := mdLocal{name: string(rune('x' + i)), typ: pool[rng.Intn(len(pool))], inferred: rng.Intn(2) == 0}
			local.expr = g.expr(local.typ, 1+rng.Intn(max(1, maxDepth-1)))
			locals = append(locals, local)
			g.params = append(g.params, mdParam{name: local.name, typ: local.typ})
		}
	}
	result := pool[rng.Intn(len(pool))]
	expr := g.expr(result, 1+rng.Intn(maxDepth))
	return &mdBody{params: params, locals: locals, result: result, expr: expr, family: family, quietOnly: g.minNums > 0}
}

// --- the test --------------------------------------------------------------

// mdSeed fixes the generated bodies and inputs.
const mdSeed = 20261201

func mdEnvInt(name string, fallback int) int {
	if text := os.Getenv(name); text != "" {
		if n, err := strconv.Atoi(text); err == nil && n >= 0 {
			return n
		}
	}
	return fallback
}

// TestModelDifferential holds the verifier's Oak-side model to the
// interpreter on generated bodies. OAK_MODEL_DIFF_ROWS sets the number of
// (body, input) rows of the random section (default 150000; the systematic
// section always runs whole), OAK_MODEL_DIFF_SEED its seed, and
// OAK_MODEL_DIFF_DEPTH the expression depth bound (default 4).
func TestModelDifferential(t *testing.T) {
	randomRows := mdEnvInt("OAK_MODEL_DIFF_ROWS", 150000)
	seed := int64(mdEnvInt("OAK_MODEL_DIFF_SEED", mdSeed))
	depth := mdEnvInt("OAK_MODEL_DIFF_DEPTH", 4)
	stats := newMDStats()

	jobs := make(chan mdJob, 256)
	type found struct {
		job     mdJob
		finding mdFinding
	}
	var foundMu sync.Mutex
	var allFound []found
	var workers sync.WaitGroup
	for range 4 {
		workers.Add(1)
		go func() {
			defer workers.Done()
			for job := range jobs {
				findings := mdCheck(job, stats, mdModes)
				if len(findings) == 0 {
					continue
				}
				foundMu.Lock()
				seen := map[string]bool{}
				for _, f := range findings {
					if !seen[f.mode] && len(allFound) < 4000 {
						seen[f.mode] = true
						allFound = append(allFound, found{job: job, finding: f})
					}
				}
				foundMu.Unlock()
			}
		}()
	}
	// Generation is sequential, so the bodies and rows are the seed's
	// whatever the workers' order.
	rng := rand.New(rand.NewSource(seed))
	mdSystematic(func(b *mdBody) {
		jobs <- mdJob{body: b, rows: mdRows(rng, b, 160, 16)}
	})
	// Rows are only spent on a body the checker admits; the admission is
	// decided here so the budget is exact (mdCheck decides it again).
	for rows := 0; rows < randomRows; {
		b := mdRandomBody(rng, depth)
		job := mdJob{body: b, rows: mdRows(rng, b, 0, 24)}
		if compiled, _ := mdCompile(b); compiled != nil {
			rows += len(job.rows)
		}
		jobs <- job
	}
	close(jobs)
	workers.Wait()

	// The report.
	keys := func(m map[string]int) []string {
		out := make([]string, 0, len(m))
		for k := range m {
			out = append(out, k)
		}
		sort.Slice(out, func(i, j int) bool {
			if m[out[i]] != m[out[j]] {
				return m[out[i]] > m[out[j]]
			}
			return out[i] < out[j]
		})
		return out
	}
	admitted, rejected := 0, 0
	for _, family := range keys(stats.bodies) {
		admitted += stats.bodies[family]
	}
	for _, n := range stats.rejected {
		rejected += n
	}
	t.Logf("seed %d: %d bodies generated, %d admitted by the checker, %d rejected; %d rows, the interpreter trapped on %d", seed, stats.generated, admitted, rejected, stats.rows, stats.interpTraps)
	sections := map[string]bool{}
	for family := range stats.bodies {
		sections[family] = true
	}
	for family := range stats.rejected {
		sections[family] = true
	}
	var names []string
	for family := range sections {
		names = append(names, family)
	}
	sort.Strings(names)
	for _, family := range names {
		t.Logf("  section %-18s %6d admitted %6d rejected", family, stats.bodies[family], stats.rejected[family])
	}
	for _, mode := range mdModes {
		declined := 0
		for _, n := range stats.declined[mode.name] {
			declined += n
		}
		t.Logf("  mode %-17s %8d rows compared (%d traps on both sides), %7d rows declined", mode.name, stats.compared[mode.name], stats.trapsAgreed[mode.name], declined)
	}
	if testing.Verbose() {
		// One line per reason: the modes mostly decline the same rows.
		most, where := map[string]int{}, map[string][]string{}
		for _, mode := range mdModes {
			for why, n := range stats.declined[mode.name] {
				most[why] = max(most[why], n)
				where[why] = append(where[why], fmt.Sprintf("%s %d", mode.name, n))
			}
		}
		for i, why := range keys(most) {
			if i == 40 {
				break
			}
			detail := "every mode"
			if rows := where[why]; len(rows) != len(mdModes) || func() bool {
				for _, mode := range mdModes {
					if stats.declined[mode.name][why] != most[why] {
						return true
					}
				}
				return false
			}() {
				detail = strings.Join(rows, ", ")
			}
			t.Logf("  declined %7d rows (%s): %s", most[why], detail, why)
		}
		sort.Strings(stats.foundLines)
		for _, line := range stats.foundLines {
			t.Logf("  found: %s", line)
		}
		for i, why := range keys(stats.declinedAll) {
			if i == 40 {
				break
			}
			t.Logf("  bodies no mode lowered: %6d: %s", stats.declinedAll[why], why)
		}
		for i, why := range keys(stats.rejectWhy) {
			if i == 25 {
				break
			}
			t.Logf("  checker rejected %6d: %s", stats.rejectWhy[why], why)
		}
	}
	for i, fault := range stats.faults {
		if i == 20 {
			t.Errorf("... and %d more harness faults", len(stats.faults)-i)
			break
		}
		t.Errorf("harness fault (an interpreter error that is not a trap): %s", fault)
	}
	for _, sample := range stats.parseSamples {
		t.Errorf("the generator wrote a body the parser refuses: %s", sample)
	}
	if admitted == 0 || stats.rows == 0 {
		t.Fatalf("nothing ran")
	}
	for _, mode := range mdModes {
		if stats.compared[mode.name] == 0 {
			t.Errorf("mode %s compared no row", mode.name)
		}
	}
	if len(allFound) == 0 {
		return
	}
	// Disagreements: shrink each, report the distinct minimal ones.
	sort.Slice(allFound, func(i, j int) bool {
		a, b := allFound[i], allFound[j]
		if len(a.finding.source) != len(b.finding.source) {
			return len(a.finding.source) < len(b.finding.source)
		}
		if a.finding.source != b.finding.source {
			return a.finding.source < b.finding.source
		}
		return a.finding.mode < b.finding.mode
	})
	byMode := map[string]int{}
	for _, f := range allFound {
		byMode[f.finding.mode]++
	}
	t.Errorf("%d (body, mode) pairs disagree with the interpreter: %v", len(allFound), byMode)
	reported := map[string]bool{}
	shrunk := 0
	for _, f := range allFound {
		if shrunk >= 400 || len(reported) >= 80 {
			break
		}
		shrunk++
		var mode mdMode
		for _, m := range mdModes {
			if m.name == f.finding.mode {
				mode = m
			}
		}
		rows := f.job.rows
		job, finding := mdShrink(f.job, mode)
		if finding.source == "" {
			finding = f.finding
		}
		key := mdNormalize(job.body.expr.String())
		if reported[key] {
			continue
		}
		reported[key] = true
		// Which readings of the model disagree on the minimal body.
		var modes []string
		for _, m := range mdModes {
			if len(mdCheck(mdJob{body: job.body, rows: rows}, nil, []mdMode{m})) != 0 {
				modes = append(modes, m.name)
			}
		}
		t.Errorf("disagreement %s    on %s: interpreter %s, model %s [%s]", strings.TrimSpace(finding.source), finding.input, finding.interp, finding.model, strings.Join(modes, ", "))
	}
}
