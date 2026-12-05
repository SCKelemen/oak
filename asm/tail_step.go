package asm

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/SCKelemen/oak/ast"
)

// A scalar tail step returns a value or enters another function. Proving the
// destination and its payload at every entry composes even for infinite cycles.
func verifyScalarTailStep(fn *Function, sig *ast.FunctionStatement, body ast.Expression) (Verdict, bool) {
	if fn.Arch == ArchRV64 || len(fn.Callees) == 0 || sig == nil {
		return Verdict{}, false
	}
	body = tailStepExpression(body)
	switch body.(type) {
	case *ast.MatchExpression, *ast.InvocationExpression:
	default:
		return Verdict{}, false
	}
	if !tailStepSignature(sig) {
		return Verdict{}, false
	}
	peers := map[string]*ast.FunctionStatement{}
	helpers := map[string]*ast.FunctionStatement{}
	labels, ok := tailStepLabels(fn, peers, helpers)
	if !ok {
		return Verdict{}, false
	}
	lo := newLowering(sig)
	lo.functions = helpers
	lo.checkedTypes = fn.CheckedTypes
	lo.applicationName = fn.ApplicationName
	// The machine side of a tail step has no trapping end (one is refused
	// below), so the two-way trap-domain obligation is that the Oak step
	// holds no trapping construct either: the lowering collects every trap
	// of the conditions and payloads, and any one of them leaves the body
	// to the general proof, which decides the trap sets.
	lo.trapDomainTracked = true
	expected := map[string]tailStepOutcome{}
	if !collectTailStepOutcomes(lo, sig, peers, body, constTerm(1, 1), expected) {
		return Verdict{}, false
	}
	for _, trap := range lo.traps {
		if trap.kind != termConst || trap.value&1 != 0 {
			return Verdict{}, false
		}
	}

	state := &symbolicState{arch: ArchArm64, regs: map[int]*term{}, notes: &pathNotes{}}
	for i, p := range sig.Parameters {
		key := p.Name.Value
		width := lo.params[key]
		v := paramTerm(key, width)
		if width < 64 {
			v = arm64EntryWord(key, v, lo.fresh, paramTerm)
		}
		state.regs[i] = v
	}
	resultClass, _ := contractClass(sig.ReturnType)
	exec := pathExecutor{arch: ArchArm64, fn: fn, items: fn.Items, labels: labels, tailJumps: []tailJump{},
		declared: map[string]int{}, checkTailFrame: fn.Frame != 0,
		hasResult: true, resultClass: resultClass, resultReg: Register{Class: resultClass}}
	if _, _, _, ok := exec.run(0, state); !ok || len(exec.tailJumps) == 0 || exec.callTraps != nil {
		return Verdict{}, false
	}
	maps.Copy(lo.fresh, exec.freshSyms)
	if exec.checkTailFrame {
		for r := 19; r <= 30; r++ {
			lo.fresh[fmt.Sprintf("entry.x%d", r)] = 64
		}
	}
	equalOn := func(path, a, b *term) bool {
		w := b.width
		a = truncate(a, w)
		if equalTerms(a, b) {
			return true
		}
		if path != nil {
			zero := constTerm(0, w)
			a, b = iteTerm(path, a, zero), iteTerm(path, b, zero)
		}
		return decideEqual(fn, lo, a, b, w, "").Kind == VerdictProven
	}
	for _, end := range exec.ends {
		path := end.path.condition()
		want, ok := expected[""]
		if end.result == trapPath || !ok || !equalOn(path, want.condition, constTerm(1, 1)) || !equalOn(path, end.result, want.words[0]) {
			return Verdict{}, false
		}
	}
	for _, jump := range exec.tailJumps {
		entry := jump.state
		path := entry.pathCondition()
		want, ok := expected[jump.target]
		if !ok || (exec.checkTailFrame && !tailFrameRestored(entry)) || !equalOn(path, want.condition, constTerm(1, 1)) {
			return Verdict{}, false
		}
		for i, word := range want.words {
			got, ok := entry.regs[i]
			if !ok || !equalOn(path, got, word) {
				return Verdict{}, false
			}
		}
	}
	names := slices.Sorted(maps.Keys(peers))
	v := verdictWithCallees(Verdict{Kind: VerdictProven, trapsAdmitted: true}, names, exec.summarized)
	v.Message = fmt.Sprintf("asm unit %s: proven equal at every scalar return or tail transfer to %s (relative to %s)", fn.Name, strings.Join(names, ", "), strings.Join(v.Callees, ", "))
	return v, true
}

func tailStepExpression(expr ast.Expression) ast.Expression {
	if block, ok := expr.(*ast.BlockExpression); ok && block.Block != nil && len(block.Block.Statements) == 1 {
		return block.Result()
	}
	return expr
}

type tailJump struct {
	target string
	state  *symbolicState
}

// Each outcome has one destination (the empty name denotes a return). Multiple
// leaves reaching it select their ABI words under disjoint source conditions.
type tailStepOutcome struct {
	condition *term
	words     []*term
}

func collectTailStepOutcomes(lo *oakLowering, sig *ast.FunctionStatement, peers map[string]*ast.FunctionStatement, expr ast.Expression, path *term, outcomes map[string]tailStepOutcome) bool {
	expr = tailStepExpression(expr)
	if match, ok := expr.(*ast.MatchExpression); ok {
		yes, no, ok := boolConditional(match)
		if !ok || !tailStepPure(match.Scrutinee, lo.params, lo.functions) {
			return false
		}
		cond, _, ok := lo.lowerCondition(match.Scrutinee)
		return ok && collectTailStepOutcomes(lo, sig, peers, yes, conjoin(path, cond), outcomes) &&
			collectTailStepOutcomes(lo, sig, peers, no, conjoin(path, notTerm(cond)), outcomes)
	}
	name := ""
	var words []*term
	if call, ok := expr.(*ast.InvocationExpression); ok && call.ResolvedMethod == "" {
		if id, ok := call.Function.(*ast.Identifier); ok && peers[id.Value] != nil {
			name = id.Value
			peer := peers[name]
			if typeText(sig.ReturnType) != typeText(peer.ReturnType) || len(call.Arguments) != len(peer.Parameters) {
				return false
			}
			for i, arg := range call.Arguments {
				word, ok := tailStepWord(lo, peer.Parameters[i].Type, arg)
				if !ok {
					return false
				}
				words = append(words, word)
			}
		}
	}
	if name == "" {
		word, ok := tailStepWord(lo, sig.ReturnType, expr)
		if !ok {
			return false
		}
		words = []*term{word}
	}
	if prev, ok := outcomes[name]; ok {
		for i, word := range words {
			words[i] = iteTerm(path, word, prev.words[i])
		}
		path = disjoin(prev.condition, path)
	}
	outcomes[name] = tailStepOutcome{condition: path, words: words}
	return true
}

func tailStepSignature(sig *ast.FunctionStatement) bool {
	if sig.Name == nil || len(sig.Parameters) > 8 || len(sig.Dispatch) != 0 || len(sig.Effects) != 0 || !tailStepType(sig.ReturnType) {
		return false
	}
	for _, p := range sig.Parameters {
		if p == nil || p.Name == nil || p.Variadic || !tailStepType(p.Type) {
			return false
		}
	}
	return true
}

func tailStepType(t ast.Expression) bool {
	switch typeText(t) {
	case "Bool", "u32", "i32", "u64", "i64":
		return true
	}
	return false
}

// Only total expressions can be evaluated eagerly on both sides of a branch.
// Each allowed helper was itself checked with an empty helper set.
func tailStepPure(expr ast.Expression, params map[string]int, helpers map[string]*ast.FunctionStatement) bool {
	switch e := expr.(type) {
	case *ast.IntegerLiteral, *ast.Boolean:
		return true
	case *ast.Identifier:
		return params[e.Value] != 0
	case *ast.InfixExpression:
		switch e.Operator {
		case "+", "-", "*", "&", "|", "^", "==", "!=", "<", "<=", ">", ">=", "&&", "||":
			return tailStepPure(e.Left, params, helpers) && tailStepPure(e.Right, params, helpers)
		}
	case *ast.PrefixExpression:
		return e.Operator == "!" && tailStepPure(e.Right, params, helpers)
	case *ast.InvocationExpression:
		id, ok := e.Function.(*ast.Identifier)
		if !ok || e.ResolvedMethod != "" {
			return false
		}
		if helper := helpers[id.Value]; helper != nil {
			if len(helper.Parameters) != len(e.Arguments) {
				return false
			}
			for _, arg := range e.Arguments {
				if !tailStepPure(arg, params, helpers) {
					return false
				}
			}
			return true
		}
		if len(e.Arguments) != 1 || !tailStepType(id) || id.Value == "Bool" {
			return false
		}
		_, literal := e.Arguments[0].(*ast.IntegerLiteral)
		return literal
	}
	return false
}

func tailStepWord(lo *oakLowering, typ, expr ast.Expression) (*term, bool) {
	if !tailStepPure(expr, lo.params, lo.functions) {
		return nil, false
	}
	bits, _, _ := contractBits(typ)
	v, _, ok := lo.lower(expr, bits)
	if !ok {
		return nil, false
	}
	return zeroExtend(truncate(v, bits), max(bits, 32)), true
}

func tailStepLabels(fn *Function, peers, helpers map[string]*ast.FunctionStatement) (map[string]int, bool) {
	labels := map[string]int{}
	mayTransfer := false
	for pc, item := range fn.Items {
		switch it := item.(type) {
		case Label:
			if _, duplicate := labels[it.Name]; duplicate {
				return nil, false
			}
			labels[it.Name] = pc
		case Instruction:
			if !mayTransfer && it.Mnemonic == "b" && len(it.Operands) == 1 {
				target, ok := it.Operands[0].(Symbol)
				mayTransfer = ok && fn.Callees[target.Name] != nil
			}
		}
	}
	if !mayTransfer {
		return nil, false
	}
	if fn.Frame != 0 && (fn.Frame < 0 || fn.Frame > 4080 || fn.Frame%16 != 0 || len(fn.Items) == 0 || !tailFrameAdjust(fn.Items[0], "sub", fn.Frame)) {
		return nil, false
	}
	for pc, item := range fn.Items {
		if _, ok := item.(Label); ok {
			continue
		}
		ins, ok := item.(Instruction)
		if !ok {
			return nil, false
		}
		if fn.Frame != 0 {
			switch {
			case pc == 0:
				continue // the sole allocation, already checked above
			case tailFrameAdjust(ins, "add", fn.Frame):
				// No intervening label: no path can fall through a release
				// to a call or a memory access outside the allocated frame.
				if pc+1 >= len(fn.Items) || !tailFrameExit(fn.Items[pc+1], labels) {
					return nil, false
				}
				continue
			}
		}
		switch ins.Mnemonic {
		case "bl":
			if fn.Frame == 0 || len(ins.Operands) != 1 {
				return nil, false
			}
			target, ok := ins.Operands[0].(Symbol)
			if !ok || target.Name == fn.Name {
				return nil, false
			}
			if _, local := labels[target.Name]; local {
				return nil, false
			}
			if helpers[target.Name] == nil {
				helper, ok := ResolveNativeCallee(ArchArm64, target.Name, fn.Callees)
				if !ok || !tailStepHelper(helper) {
					return nil, false
				}
				helpers[target.Name] = helper
			}
		case "ldr", "str", "ldp", "stp":
			if !tailFrameMemory(ins, fn.Frame) {
				return nil, false
			}
		case "b", "b.", "cbz", "cbnz", "tbz", "tbnz":
			if len(ins.Operands) == 0 {
				return nil, false
			}
			target, ok := ins.Operands[len(ins.Operands)-1].(Symbol)
			if !ok {
				return nil, false
			}
			if to, local := labels[target.Name]; local {
				if to <= pc {
					return nil, false
				}
			} else {
				peer, ok := ResolveNativeCallee(ArchArm64, target.Name, fn.Callees)
				if ins.Mnemonic != "b" || target.Name == fn.Name || !ok || !tailStepSignature(peer) {
					return nil, false
				}
				peers[target.Name] = peer
			}
		case "ret":
			if len(ins.Operands) != 0 {
				return nil, false
			}
		default:
			if !arm64RegisterArithmetic(ins.Mnemonic) {
				return nil, false
			}
		}
		for _, op := range ins.Operands {
			r, reg := operandRegister(op)
			if !reg {
				continue
			}
			if (r.Class != ClassX && r.Class != ClassW) || r.Num == 18 || (fn.Frame == 0 && r.Num > 17 && !r.ZeroRegister()) {
				return nil, false
			}
		}
	}
	return labels, len(peers) != 0
}

// BL summaries truncate arguments to their declared width. Use integer words
// here, for which every possible register payload is a valid argument.
func tailStepHelper(helper *ast.FunctionStatement) bool {
	if !tailStepSignature(helper) || typeText(helper.ReturnType) == "Bool" {
		return false
	}
	for _, p := range helper.Parameters {
		if typeText(p.Type) == "Bool" {
			return false
		}
	}
	return tailStepPure(tailStepExpression(helper.Body), newLowering(helper).params, nil)
}

func tailFrameAdjust(item Item, mnemonic string, size int64) bool {
	ins, ok := item.(Instruction)
	if !ok || ins.Mnemonic != mnemonic || len(ins.Operands) != 3 {
		return false
	}
	dst, d := ins.Operands[0].(Register)
	src, s := ins.Operands[1].(Register)
	imm, i := ins.Operands[2].(Immediate)
	return d && s && i && dst.Class == ClassSP && src.Class == ClassSP && imm == (Immediate{Value: size})
}

func tailFrameExit(item Item, labels map[string]int) bool {
	ins, ok := item.(Instruction)
	if !ok {
		return false
	}
	if ins.Mnemonic == "b" && len(ins.Operands) == 1 {
		target, ok := ins.Operands[0].(Symbol)
		_, local := labels[target.Name]
		return ok && !local
	}
	return ins.Mnemonic == "ret" && len(ins.Operands) == 0
}

func tailFrameMemory(ins Instruction, size int64) bool {
	count := 1
	if ins.Mnemonic == "ldp" || ins.Mnemonic == "stp" {
		count = 2
	}
	if len(ins.Operands) != count+1 {
		return false
	}
	mem, ok := ins.Operands[count].(Memory)
	if !ok || mem.Base.Class != ClassSP || mem.Mode != MemOffset || mem.Index != nil || mem.MulVL {
		return false
	}
	first, ok := ins.Operands[0].(Register)
	if !ok || (first.Class != ClassX && first.Class != ClassW) {
		return false
	}
	if count == 2 {
		second, ok := ins.Operands[1].(Register)
		if !ok || second.Class != first.Class || (ins.Mnemonic == "ldp" && first.Num == second.Num) {
			return false
		}
	}
	bytes := memorySize(ins.Mnemonic, first.Class)
	return mem.Offset >= 0 && mem.Offset <= size-bytes && mem.Offset%(bytes/int64(count)) == 0
}

// A tail transfer inherits the caller's return address and preserved GPRs
// exactly as a return would. Check all 64 bits on each reachable exit.
func tailFrameRestored(state *symbolicState) bool {
	if state.disp != 0 {
		return false
	}
	for r := 19; r <= 30; r++ {
		value, ok := state.read(Register{Class: ClassX, Num: r})
		if !ok || !equalTerms(value, paramTerm(fmt.Sprintf("entry.x%d", r), 64)) {
			return false
		}
	}
	return true
}
