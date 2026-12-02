package asm

import (
	"fmt"
	"os"
	"regexp"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/semir"
)

// System effects (docs/spec/94-assembler.md §8, "System effects").
//
// A system-register write, a barrier, a TLB maintenance instruction, an
// event-control instruction and an exception return have no value the
// bit-vector model can state: what they do is the processor's. The
// verifier therefore claims nothing about what they do. It proves one
// thing only: that the machine body performs the same ordered sequence of
// them as the Oak body, each with the same operand values, at the same
// position among the stores, on the same inputs.
//
// Each such instruction is one uninterpreted event:
//
//   - its identity — the mnemonic with its register name, option and
//     immediate (`msr hcr_el2`, `dsb ish`, `tlbi vmalls12e1is`,
//     `msr daifset, #2`, `isb`, `eret`); a system register is identified
//     by its encoding (op0, op1, CRn, CRm, op2) in Arm's table, so two
//     names of one register are one identity;
//   - the 64-bit values of its register operands (the value `msr` writes);
//   - the condition under which it runs (it is reached, no trap before it);
//   - the stores made before it, span by span, in order;
//   - the span loads made before it, in order (a system instruction may
//     change what a load observes, so a load never crosses one).
//
// The Oak side's events are the body's instruction functions in statement
// position, in evaluation order (semir's catalogs name the instruction of
// each). Two bodies agree when their event lists have one length and, pair
// by pair in order, one identity, equivalent conditions on every well-typed
// input (so the events before a trap are the same events), equal operand
// values where the event runs, and the same ordered stores and the same
// ordered loads before it.
// Nothing reorders, merges, drops or duplicates an event, and a store
// never crosses one. Oak.SystemEffects (Lean) proves what the comparison
// is worth: lists that agree perform the same steps in the same order, so
// they leave the same processor state under any meaning of the steps.
//
// What stays outside, and leaves a body trusted with its reason: `mrs`
// (a read's value depends on the events before it), every other system
// instruction, a system instruction in a body with a conditional branch, a
// loop or a call (the paths could reach different sequences), one reached
// through a call on the Oak side, one in a function with a result, and a
// body that also writes package state. What the model never proves: what
// an instruction does, that the assembler encodes it as Arm specifies, and
// that the register name is the register the programmer meant.

// sysEvent is one system effect on a path.
type sysEvent struct {
	// key is the identity two events must share; name is how a verdict
	// spells it.
	key, name string
	// values are the register operands at 64 bits, in operand order.
	values []*term
	// guard is the 1-bit condition under which the event runs (nil: on
	// every input): no trap precedes it.
	guard *term
	// writes are the span stores made before the event, by span, oldest
	// first.
	writes map[string][]*spanWrite
	// loads counts the span reads made before the event: a prefix of the
	// side's recorded loads (spanReader.loads).
	loads int
	// transfer marks an exception return: control leaves the body. The
	// machine side keeps the general registers it held (regs); the Oak
	// side names the registers it hands over and their values (carries).
	transfer bool
	regs     map[int]*term
	carries  []sysCarry
}

// sysCarry is one general register an exception return hands to its
// target, with the value the Oak body gives it.
type sysCarry struct {
	reg   int
	value *term
}

// systemEffectMnemonics are the instructions the event model covers.
var systemEffectMnemonics = map[string]bool{
	"msr": true, "dsb": true, "dmb": true, "isb": true, "tlbi": true,
	"eret": true, "wfi": true, "wfe": true, "sev": true,
}

// genericSysRegName matches the encoding-spelled register names
// (`s3_4_c1_c1_0`), which the event model does not read.
var genericSysRegName = regexp.MustCompile(`^s[0-9]+_[0-9]+_c[0-9]+_c[0-9]+_[0-9]+$`)

// systemEffectOf reads an instruction as an event: its identity, its
// spelling, and its register operands. Only the canonical spellings are
// read — a barrier by its option name, a register by its architectural
// name — so that two different identities are two different instructions;
// any other spelling is refused with its reason.
func systemEffectOf(instr Instruction) (key, name string, regs []Register, reason string, ok bool) {
	refuse := func(format string, args ...any) (string, string, []Register, string, bool) {
		return "", "", nil, fmt.Sprintf(format, args...), false
	}
	if !systemEffectMnemonics[instr.Mnemonic] {
		return refuse("instruction %s", instr.Mnemonic)
	}
	operands := instr.Operands
	plain := func() (string, string, []Register, string, bool) {
		return instr.Mnemonic, instr.Mnemonic, nil, "", true
	}
	option := func(operand Operand) (string, bool) {
		opt, isOption := operand.(Option)
		if !isOption || opt.Mul != 0 || opt.Name == "" {
			return "", false
		}
		return strings.ToLower(opt.Name), true
	}
	generalRegister := func(operand Operand) (Register, bool) {
		reg, isReg := operand.(Register)
		if !isReg || reg.Class != ClassX {
			return Register{}, false
		}
		return reg, true
	}
	switch instr.Mnemonic {
	case "eret", "wfi", "wfe", "sev":
		if len(operands) != 0 {
			return refuse("%s with an operand", instr.Mnemonic)
		}
		return plain()
	case "isb":
		// `isb sy` is `isb`; only the bare spelling is read.
		if len(operands) != 0 {
			return refuse("isb with an operand (the system-effect model reads only the bare spelling)")
		}
		return plain()
	case "dsb", "dmb":
		if len(operands) != 1 {
			return refuse("%s without one option", instr.Mnemonic)
		}
		scope, isOption := option(operands[0])
		if !isOption {
			return refuse("%s with an operand that is not an option name", instr.Mnemonic)
		}
		name := instr.Mnemonic + " " + scope
		return name, name, nil, "", true
	case "tlbi":
		if len(operands) != 1 && len(operands) != 2 {
			return refuse("tlbi without an operation")
		}
		operation, isOption := option(operands[0])
		if !isOption {
			return refuse("tlbi with an operand that is not an operation name")
		}
		name := "tlbi " + operation
		if len(operands) == 2 {
			reg, isReg := generalRegister(operands[1])
			if !isReg {
				return refuse("tlbi with an operand that is not a 64-bit general register")
			}
			regs = []Register{reg}
		}
		return name, name, regs, "", true
	case "msr":
		if len(operands) != 2 {
			return refuse("msr without two operands")
		}
		sysreg, isSysReg := operands[0].(SysReg)
		if !isSysReg || sysreg.Name == "" {
			return refuse("msr without a system register name")
		}
		register := strings.ToLower(sysreg.Name)
		if genericSysRegName.MatchString(register) {
			return refuse("msr to a register spelled by its encoding (%s)", register)
		}
		if imm, isImm := operands[1].(Immediate); isImm {
			// A PSTATE field written from an immediate: the field and the
			// immediate are the identity.
			if imm.Shift != 0 || imm.MSL {
				return refuse("msr with a shifted immediate")
			}
			name := fmt.Sprintf("msr %s, #%d", register, imm.Value)
			return name, name, nil, "", true
		}
		reg, isReg := generalRegister(operands[1])
		if !isReg {
			return refuse("msr from an operand that is not a 64-bit general register")
		}
		encoding, known := systemRegisterEncodings[register]
		if !known {
			return refuse("msr to a register outside Arm's table (%s)", register)
		}
		key := fmt.Sprintf("msr s%d_%d_c%d_c%d_%d", encoding.Op0, encoding.Op1, encoding.CRn, encoding.CRm, encoding.Op2)
		return key, "msr " + register, []Register{reg}, "", true
	}
	return refuse("instruction %s", instr.Mnemonic)
}

// systemControlRefusal is the reason a body mixing system instructions
// with control flow stays trusted.
const systemControlRefusal = "a system instruction in a body with a conditional branch, a loop or a call (the system-effect model reads one straight path with its trap guards)"

// noteControl records a fork, a loop or a call. After a system event it
// is refused: the event list would no longer be one path's.
func (x *pathExecutor) noteControl() (string, bool) {
	x.controlSeen = true
	if x.sysSeen {
		return systemControlRefusal, false
	}
	return "", true
}

// systemEffect executes one system instruction as an event of the path.
// ended reports an exception return: the path ends there.
func (x *pathExecutor) systemEffect(instr Instruction, state *symbolicState) (ended bool, reason string, ok bool) {
	if x.arch == ArchRV64 {
		return false, fmt.Sprintf("instruction %s", instr.Mnemonic), false
	}
	if x.controlSeen || state.path != nil {
		return false, systemControlRefusal, false
	}
	key, name, regs, reason, ok := systemEffectOf(instr)
	if !ok {
		return false, reason, false
	}
	event := &sysEvent{key: key, name: name, guard: notTrapped(state.trapped), writes: cloneWrites(state.writes), loads: len(x.spanReader.loads)}
	for _, reg := range regs {
		value, bound := state.read(reg)
		if !bound {
			return false, "unbound register read", false
		}
		event.values = append(event.values, adaptWidth(value, 64))
	}
	if instr.Mnemonic == "eret" {
		if x.hasResult {
			return false, "an exception return in a function with a result", false
		}
		event.transfer = true
		event.regs = make(map[int]*term, len(state.regs))
		for num, value := range state.regs {
			event.regs[num] = value
		}
	}
	state.sysEvents = append(state.sysEvents[:len(state.sysEvents):len(state.sysEvents)], event)
	x.sysSeen = true
	return event.transfer, "", true
}

// notTrapped is the condition that no trap guard so far was taken.
func notTrapped(trapped *term) *term {
	if trapped == nil {
		return nil
	}
	return notTerm(truncate(trapped, 1))
}

// noteSystemTrace keeps the events of a path that reached its end.
func (x *pathExecutor) noteSystemTrace(state *symbolicState) {
	x.sysEnds++
	x.sysTrace = state.sysEvents
}

// systemEffectMember reads `arm64.<member>(…)` in statement position as
// an instruction function with an effect.
func systemEffectMember(expr ast.Expression) (call *ast.InvocationExpression, member string, ok bool) {
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall {
		return nil, "", false
	}
	access, isDot := call.Function.(*ast.IndexExpression)
	if !isDot || !access.Dot || !libraryCall(call) {
		return nil, "", false
	}
	library, isLibrary := access.Left.(*ast.Identifier)
	name, isMember := access.Index.(*ast.Identifier)
	if !isLibrary || !isMember || library.Value != "arm64" {
		return nil, "", false
	}
	if _, found, write := semir.LookupArm64SysRegMember(name.Value); found && write {
		return call, name.Value, true
	}
	if _, isBarrier := semir.LookupArm64Barrier(name.Value); isBarrier {
		return call, name.Value, true
	}
	if _, isTLBI := semir.LookupArm64TLBI(name.Value); isTLBI {
		return call, name.Value, true
	}
	if _, isEvent := semir.LookupArm64EventControl(name.Value); isEvent {
		return call, name.Value, true
	}
	if _, isTransfer := semir.LookupArm64ControlTransfer(name.Value); isTransfer {
		return call, name.Value, true
	}
	return nil, "", false
}

// systemFence reads an atomic fence in statement position: the barrier it
// is (docs/spec/65-machine-memory.md, the atomics table: an acquire fence is
// `dmb ishld`; a release, acquire-release or sequentially consistent one
// `dmb ish`), "" for an order with no barrier of its own.
func systemFence(expr ast.Expression) (key string, ok bool) {
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall || call.ResolvedMethod != "" {
		return "", false
	}
	ident, isIdent := call.Function.(*ast.Identifier)
	if !isIdent {
		return "", false
	}
	spec, isAtomic := semir.LookupAtomicBuiltin(ident.Value)
	if !isAtomic || spec.Kind != semir.AtomicBuiltinFence {
		return "", false
	}
	switch spec.Order {
	case semir.MemoryOrderAcquire:
		return "dmb ishld", true
	case semir.MemoryOrderRelease, semir.MemoryOrderAcqRel, semir.MemoryOrderSeqCst:
		return "dmb ish", true
	}
	return "", true
}

// oakBarrierScope spells a barrier scope as the instruction's option. It
// is the verifier's own reading of the catalog, not the code generator's.
func oakBarrierScope(scope semir.BarrierScope) (string, bool) {
	switch scope {
	case semir.BarrierScopeISHLD:
		return "ishld", true
	case semir.BarrierScopeISH:
		return "ish", true
	case semir.BarrierScopeSY:
		return "sy", true
	}
	return "", false
}

// catalogEvent is the event of a catalog instruction written as assembly
// text (`tlbi vmalls12e1is`, `msr daifset, #2`), which takes no register.
func catalogEvent(text string) (key, name, reason string, ok bool) {
	instr, err := ParseInstructionLine(ArchArm64, text, 0)
	if err != nil {
		return "", "", fmt.Sprintf("the catalog instruction %q does not parse", text), false
	}
	key, name, regs, reason, ok := systemEffectOf(instr)
	if !ok {
		return "", "", reason, false
	}
	if len(regs) != 0 {
		return "", "", fmt.Sprintf("the catalog instruction %q takes a register", text), false
	}
	return key, name, "", true
}

// lowerSystemEffect lowers an instruction function with an effect, in
// statement position, as an event of the Oak body. It is accepted only
// among the top-level statements of the verified function's own body, on
// every input that reaches it (no conditional, loop or call around it):
// there each statement is lowered once, in evaluation order. last reports
// the body's final statement, the only place of an exception return.
func (lo *oakLowering) lowerSystemEffect(expr ast.Expression, last bool) (handled bool, reason string, ok bool) {
	if key, isFence := systemFence(expr); isFence {
		// An atomic fence is its barrier. Outside the top-level statements
		// it is left to lowerAtomic, which passes it over and notes that.
		if !lo.systemEffects || lo.unitDepth != 1 || lo.path != nil || len(lo.inlining) != 0 || lo.quantifierTraps != nil || lo.arch == ArchRV64 || lo.sysEnded || key == "" {
			return false, "", false
		}
		lo.sysEvents = append(lo.sysEvents, &sysEvent{key: key, name: key, writes: cloneWrites(lo.writes), loads: len(lo.spanReader.loads), guard: notTrapped(disjoinTraps(lo.traps))})
		return true, "", true
	}
	call, member, isEffect := systemEffectMember(expr)
	if !isEffect {
		return false, "", false
	}
	outside := fmt.Sprintf("the instruction function arm64.%s outside the top-level statements of the verified body", member)
	if !lo.systemEffects || lo.unitDepth != 1 || lo.path != nil || len(lo.inlining) != 0 || lo.quantifierTraps != nil {
		return true, outside, false
	}
	if lo.arch == ArchRV64 {
		return true, fmt.Sprintf("the instruction function arm64.%s on another architecture", member), false
	}
	if lo.sysEnded {
		return true, "a statement after an exception return", false
	}
	event := &sysEvent{writes: cloneWrites(lo.writes)}
	switch {
	case isSysRegWrite(member):
		spec, _, _ := semir.LookupArm64SysRegMember(member)
		if len(call.Arguments) != 1 {
			return true, fmt.Sprintf("arm64.%s without one argument", member), false
		}
		register := strings.ToLower(spec.Asm)
		encoding, known := systemRegisterEncodings[register]
		if !known {
			return true, fmt.Sprintf("arm64.%s names a register outside Arm's table (%s)", member, register), false
		}
		value, reason, ok := lo.lower(call.Arguments[0], 64)
		if !ok {
			return true, reason, false
		}
		event.key = fmt.Sprintf("msr s%d_%d_c%d_c%d_%d", encoding.Op0, encoding.Op1, encoding.CRn, encoding.CRm, encoding.Op2)
		event.name = "msr " + register
		event.values = []*term{adaptWidth(value, 64)}
	case isBarrierMember(member):
		spec, _ := semir.LookupArm64Barrier(member)
		if len(call.Arguments) != 0 {
			return true, fmt.Sprintf("arm64.%s with an argument", member), false
		}
		switch spec.Operation {
		case semir.BarrierISB:
			event.key = "isb"
		case semir.BarrierDMB, semir.BarrierDSB:
			scope, known := oakBarrierScope(spec.Scope)
			if !known {
				return true, fmt.Sprintf("arm64.%s with a scope outside the system-effect model", member), false
			}
			if spec.Operation == semir.BarrierDMB {
				event.key = "dmb " + scope
			} else {
				event.key = "dsb " + scope
			}
		default:
			return true, fmt.Sprintf("the barrier arm64.%s", member), false
		}
		event.name = event.key
	default:
		var text string
		var carries []string
		if spec, isTLBI := semir.LookupArm64TLBI(member); isTLBI {
			text = spec.Instruction
		} else if spec, isEvent := semir.LookupArm64EventControl(member); isEvent {
			text = spec.Instruction
		} else if spec, isTransfer := semir.LookupArm64ControlTransfer(member); isTransfer {
			text, carries = spec.Instruction, spec.Carries
			if text != "eret" {
				return true, fmt.Sprintf("the control transfer arm64.%s", member), false
			}
			if !last {
				return true, "a statement after an exception return", false
			}
			event.transfer = true
		} else {
			return true, outside, false
		}
		if len(call.Arguments) != len(carries) {
			return true, fmt.Sprintf("arm64.%s with %d arguments", member, len(call.Arguments)), false
		}
		// Every carried value is evaluated before any is handed over.
		for k, register := range carries {
			num, err := strconv.Atoi(strings.TrimPrefix(register, "x"))
			if err != nil || !strings.HasPrefix(register, "x") || num < 0 || num > 30 {
				return true, fmt.Sprintf("arm64.%s carries %s", member, register), false
			}
			value, reason, ok := lo.lower(call.Arguments[k], 64)
			if !ok {
				return true, reason, false
			}
			event.carries = append(event.carries, sysCarry{reg: num, value: adaptWidth(value, 64)})
		}
		key, name, reason, ok := catalogEvent(text)
		if !ok {
			return true, reason, false
		}
		event.key, event.name = key, name
	}
	// The traps lowered so far are the Oak traps that precede the event
	// (the operands' own included): it runs where none of them holds. The
	// loads so far — the operands' own included — precede it too.
	event.guard = notTrapped(disjoinTraps(lo.traps))
	event.loads = len(lo.spanReader.loads)
	lo.sysEvents = append(lo.sysEvents, event)
	if event.transfer {
		lo.sysEnded = true
	}
	return true, "", true
}

func isSysRegWrite(member string) bool {
	_, found, write := semir.LookupArm64SysRegMember(member)
	return found && write
}

func isBarrierMember(member string) bool {
	_, isBarrier := semir.LookupArm64Barrier(member)
	return isBarrier
}

// hasSystemEffects reports a body the event model must have decided
// before any verdict of proof stands: a machine body holding one of the
// model's instructions, or an Oak body holding an instruction function
// with an effect among its top-level statements (the only place the
// lowering accepts one).
func hasSystemEffects(fn *Function, oakBody ast.Expression) bool {
	if fn != nil {
		for _, item := range fn.Items {
			if instr, isInstr := item.(Instruction); isInstr && systemEffectMnemonics[instr.Mnemonic] {
				return true
			}
		}
	}
	return oakBodyHasSystemEffects(oakBody)
}

func oakBodyHasSystemEffects(oakBody ast.Expression) bool {
	block, isBlock := oakBody.(*ast.BlockExpression)
	if !isBlock || block.Block == nil {
		return false
	}
	for _, stmt := range block.Block.Statements {
		if s, isExpr := stmt.(*ast.ExpressionStatement); isExpr {
			if _, _, isEffect := systemEffectMember(s.Expression); isEffect {
				return true
			}
			if _, isFence := systemFence(s.Expression); isFence {
				return true
			}
		}
	}
	return false
}

// systemEffectsNote is the end of a verdict proven under the event model.
func systemEffectsNote(names []string) string {
	if len(names) == 0 {
		return ""
	}
	plural := "s"
	if len(names) == 1 {
		plural = ""
	}
	return fmt.Sprintf("; its %d system instruction%s proven as an ordered sequence of system effects (%s), in order with its stores — what each instruction does, its encoding, and its register name are trusted", len(names), plural, strings.Join(names, "; "))
}

// verifySystemEffects decides the system effects of a body whose values
// and memory are proven (result): the machine's events against the Oak
// body's, pair by pair. A body without events on either side passes
// through. A proof names the events (Verdict.SystemEffects); a definite
// difference — another instruction, another count, another value, an
// event the Oak body performs where the machine has trapped — is a
// mismatch; anything the model cannot express or decide leaves the body
// trusted.
func verifySystemEffects(fn *Function, sig *ast.FunctionStatement, oakBody ast.Expression, exec *pathExecutor, result Verdict) Verdict {
	if result.Kind != VerdictProven {
		return result
	}
	// The atomic fences off the top level and the strength of the atomic
	// accesses first, for every body (asm/ordering.go).
	ordered, decided := verifyOrdering(fn, sig, exec, result)
	if ordered.Kind != VerdictProven {
		return ordered
	}
	result.orderingDecided = decided
	machineHas := exec != nil && exec.sysSeen
	if !machineHas && !oakBodyHasSystemEffects(oakBody) {
		return result
	}
	trusted := func(format string, args ...any) Verdict {
		return verdictWithCallees(Verdict{
			Kind:    VerdictTrusted,
			Message: fmt.Sprintf("asm unit %s: not verified (%s) — trusted per docs/spec/94-assembler.md §5", fn.Name, fmt.Sprintf(format, args...)),
		}, result.Callees)
	}
	mismatch := func(format string, args ...any) Verdict {
		return verdictWithCallees(Verdict{
			Kind:    VerdictMismatch,
			Message: fmt.Sprintf("asm unit %s disagrees with its Oak body in its system effects: %s", fn.Name, fmt.Sprintf(format, args...)),
		}, result.Callees)
	}
	if exec == nil {
		return trusted("system instructions without a machine execution")
	}
	if exec.hasResult {
		return trusted("system instructions in a function with a result")
	}
	if exec.controlSeen || len(exec.loops) != 0 || len(exec.summarized) != 0 || exec.callSites != 0 {
		return trusted(systemControlRefusal)
	}
	if machineHas && exec.sysEnds != 1 {
		return trusted("system instructions on %d returning paths", exec.sysEnds)
	}
	if len(exec.cells) != 0 {
		return trusted("package state written in a body with system instructions")
	}
	if exec.cellRead {
		return trusted("a package cell read in a body with system instructions (the read's place among them is not compared)")
	}
	if _, isTail := tailRecursionAsLoop(sig, oakBody); isTail {
		return trusted("system instructions in a tail-recursive body")
	}
	// The Oak side, lowered once more with its traps collected in
	// evaluation order (verifyTrapDomain's lowering): the events, each
	// with the traps before it and the stores before it.
	source := prepareLowering(fn, sig, nil)
	source.expandCallApplications = true
	source.trapDomainTracked = true
	source.resultChunk = exec.resultChunk
	if exec.notes != nil {
		source.shiftGuardMax = exec.notes.shiftGuardMax
	}
	for name, width := range exec.freshSyms {
		source.fresh[name] = width
	}
	source.spanReader.record = true // the loads, to place them among the events
	if reason, ok := source.lowerUnitBody(oakBody); !ok {
		return trusted("the Oak body contains %s", reason)
	}
	if len(source.loops) != 0 {
		return trusted(systemControlRefusal)
	}
	if len(source.writtenCells()) != 0 {
		return trusted("package state written in a body with system instructions")
	}
	if source.sysSkipped {
		return trusted("an atomic fence the Oak body reaches through a call, a conditional or a value, outside the system-effect model")
	}
	if exec.spanReader.overflow || source.spanReader.overflow || (machineHas && !exec.spanReader.record) {
		return trusted("more loads than the system-effect comparison records")
	}
	machineLoads, oakLoads := exec.spanReader.loads, source.spanReader.loads
	placed := 0 // the loads compared so far: those before the last event
	machine, oak := exec.sysTrace, source.sysEvents
	names := func(events []*sysEvent) string {
		if len(events) == 0 {
			return "none"
		}
		out := make([]string, len(events))
		for k, event := range events {
			out[k] = event.name
		}
		return strings.Join(out, "; ")
	}
	if len(machine) != len(oak) {
		return mismatch("the machine performs %d (%s), the Oak body %d (%s)", len(machine), names(machine), len(oak), names(oak))
	}
	for k := range machine {
		if machine[k].key != oak[k].key || machine[k].transfer != oak[k].transfer {
			return mismatch("effect %d of %d is %s on the machine and %s in the Oak body (machine: %s; Oak: %s)", k+1, len(machine), machine[k].name, oak[k].name, names(machine), names(oak))
		}
	}
	// The only premise is a well-typed input (union tags): no machine
	// trap is excluded, so the conditions are compared on every input.
	typed := source.domainCondition()
	if typed == nil {
		typed = constTerm(1, 1)
	}
	trace := os.Getenv("OAK_VERIFY_TRACE") != ""
	implies := func(premise, a, b *term) (bool, bool) {
		return impliesEqual(premise, a, b, source.declaredWidth)
	}
	always := constTerm(1, 1)
	guardOf := func(event *sysEvent) *term {
		if event.guard == nil {
			return always
		}
		return truncate(event.guard, 1)
	}
	for k := range machine {
		m, o := machine[k], oak[k]
		at := fmt.Sprintf("effect %d of %d (%s)", k+1, len(machine), o.name)
		// The same inputs reach the event on both sides: the events
		// before a trap are then the same events.
		holds, decided := implies(typed, guardOf(m), guardOf(o))
		if trace {
			fmt.Fprintf(os.Stderr, "verify %s: system %s: conditions holds=%v decided=%v\n  machine: %s\n  oak: %s\n", fn.Name, at, holds, decided, guardOf(m), guardOf(o))
		}
		if decided && !holds {
			// The conditions differ on some input. Where the Oak body
			// performs the event and the machine has already trapped, the
			// machine drops an event the Oak body makes: definite. The
			// other direction — the machine performs it where the Oak
			// lowering collected a trap — is what an elided guard looks
			// like, and the facts that would justify one are the
			// checker's, not this comparison's: not proven, not refuted.
			covers, coverDecided := implies(binaryTerm("and", typed, guardOf(o)), guardOf(m), always)
			if coverDecided && covers {
				return trusted("%s runs on the machine on inputs where the Oak body has trapped before it", at)
			}
			return mismatch("the machine has trapped before %s on inputs where the Oak body performs it", at)
		}
		if !decided {
			return trusted("%s is not proven to run on the same inputs on both sides", at)
		}
		active := binaryTerm("and", typed, guardOf(o))
		if len(m.values) != len(o.values) {
			return mismatch("%s takes %d register operand(s) on the machine and %d in the Oak body", at, len(m.values), len(o.values))
		}
		for v := range m.values {
			holds, decided := implies(active, m.values[v], o.values[v])
			if trace {
				fmt.Fprintf(os.Stderr, "verify %s: system %s: value holds=%v decided=%v\n  machine: %s\n  oak: %s\n", fn.Name, at, holds, decided, m.values[v], o.values[v])
			}
			if decided && !holds {
				return mismatch("%s takes another value on the machine than in the Oak body", at)
			}
			if !decided {
				return trusted("the value of %s is not proven equal on both sides", at)
			}
		}
		for _, carry := range o.carries {
			held, bound := m.regs[carry.reg]
			if !bound {
				return trusted("%s hands over x%d, which the machine body never wrote", at, carry.reg)
			}
			holds, decided := implies(active, adaptWidth(held, 64), carry.value)
			if decided && !holds {
				return mismatch("%s hands over another x%d on the machine than in the Oak body", at, carry.reg)
			}
			if !decided {
				return trusted("the x%d %s hands over is not proven equal on both sides", carry.reg, at)
			}
		}
		// The loads before the event: the same ordered loads. Each read a
		// side makes through a span — a parameter's, a table's, a frame
		// array's — is one load, named by the cell it falls through to
		// (the entry element: the span and the index). A load never
		// crosses an event: one moved, added or dropped leaves the body
		// trusted, never a mismatch — a forwarded or repeated load is not
		// told from a moved one.
		if m.loads != o.loads || m.loads > len(machineLoads) || o.loads > len(oakLoads) || m.loads < placed {
			return trusted("the loads before %s are not proven the same ordered loads on both sides (%d on the machine, %d in the Oak body)", at, m.loads, o.loads)
		}
		for ; placed < m.loads; placed++ {
			ml, ol := machineLoads[placed], oakLoads[placed]
			same := ml.base.width == ol.base.width
			if same && !equalTerms(ml.base, ol.base) {
				holds, decided := implies(active, ml.base, ol.base)
				same = decided && holds
			}
			if same {
				holds, decided := implies(active, truncate(ml.index, 32), truncate(ol.index, 32))
				same = decided && holds
			}
			if !same {
				return trusted("load %d before %s is not proven the same load on both sides", placed+1, at)
			}
		}
		// The stores before the event: the same ordered stores, span by
		// span. A body's own frame arrays are no one else's memory.
		spans := map[string]bool{}
		for span := range m.writes {
			spans[span] = true
		}
		for span := range o.writes {
			spans[span] = true
		}
		sorted := make([]string, 0, len(spans))
		for span := range spans {
			sorted = append(sorted, span)
		}
		sort.Strings(sorted)
		for _, span := range sorted {
			if exec.localSpans[span] || source.localSpans[span] {
				continue
			}
			if !writeLogsEqualUnder(o.writes[span], m.writes[span], active, implies) {
				return trusted("the stores to %s before %s are not proven the same ordered stores on both sides (%d on the machine, %d in the Oak body)", span, at, len(m.writes[span]), len(o.writes[span]))
			}
		}
	}
	effects := make([]string, len(oak))
	for k, event := range oak {
		effects[k] = event.name
	}
	result.SystemEffects = effects
	result.Message += systemEffectsNote(effects)
	return result
}

// ValidSystemEffects reports a list a verdict of the given kind may carry
// (Verdict.SystemEffects): none unless it is a proof, and then event names
// as this verifier spells them — a mnemonic of the model, then its register
// name, option or immediate. A stored verdict that fails it is not read.
func ValidSystemEffects(kind VerdictKind, names []string) bool {
	if len(names) == 0 {
		return true
	}
	if kind != VerdictProven || len(names) > stepBudget {
		return false
	}
	for _, name := range names {
		if name == "" || len(name) > 64 {
			return false
		}
		mnemonic, rest, _ := strings.Cut(name, " ")
		if !systemEffectMnemonics[mnemonic] {
			return false
		}
		for _, c := range rest {
			switch {
			case c >= 'a' && c <= 'z', c >= '0' && c <= '9', c == '_', c == ' ', c == ',', c == '#':
			default:
				return false
			}
		}
	}
	return true
}
